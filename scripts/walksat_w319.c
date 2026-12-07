#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <time.h>
#include <omp.h>

#define MAXV 400
#define MAXC 40000
#define MAXLEN 20

typedef struct { int len; int vars[MAXLEN]; int pol[MAXLEN]; } CClause;

static CClause cls[MAXC];
static int nclauses = 0, N = 348, K = 19;
static int occ_pos[MAXV][4000], occ_pos_n[MAXV];
static int occ_neg[MAXV][4000], occ_neg_n[MAXV];

static void build(int k, int n) {
    N = n; K = k; nclauses = 0;
    memset(occ_pos_n, 0, sizeof(occ_pos_n));
    memset(occ_neg_n, 0, sizeof(occ_neg_n));
    for (int a = 0; a < n; a++) {
        for (int d = 1; a + 2 * d < n; d++) {
            CClause *c = &cls[nclauses];
            c->len = 3;
            for (int t = 0; t < 3; t++) {
                int v = a + t * d;
                c->vars[t] = v; c->pol[t] = 1;
                occ_pos[v][occ_pos_n[v]++] = nclauses;
            }
            nclauses++;
        }
    }
    for (int a = 0; a < n; a++) {
        for (int d = 1; a + (k - 1) * d < n; d++) {
            CClause *c = &cls[nclauses];
            c->len = k;
            for (int t = 0; t < k; t++) {
                int v = a + t * d;
                c->vars[t] = v; c->pol[t] = 0;
                occ_neg[v][occ_neg_n[v]++] = nclauses;
            }
            nclauses++;
        }
    }
}

static uint64_t rng_next(uint64_t *s) {
    uint64_t x = *s; x ^= x << 13; x ^= x >> 7; x ^= x << 17; return (*s = x);
}

static int solve_sls(int max_restarts, int max_steps, int *best_out) {
    volatile int found = 0;
    // Fixed-point probSAT break weights: w[b] = round(2^20 / 2.6^b)
    static const uint32_t prob_w[16] = {
        1048576, 403298, 155115, 59660, 22946, 8825, 3394, 1305,
        502, 193, 74, 29, 11, 4, 2, 1
    };
    #pragma omp parallel num_threads(8)
    {
        int tid = omp_get_thread_num();
        uint64_t rng = ((uint64_t)time(NULL) + 1234567ULL) ^ (0x9e3779b97f4a7c15ULL * (tid + 1));
        int val[MAXV], sat_cnt[MAXC], unsat[MAXC], unsat_pos[MAXC];
        int n_unsat = 0;
        int min_seen = 999999;
        for (int restart = 0; restart < max_restarts && !found; restart++) {
            n_unsat = 0;
            for (int v = 0; v < N; v++) val[v] = (rng_next(&rng) % 6 != 0) ? 1 : 0;
            for (int i = 0; i < nclauses; i++) {
                int sc = 0;
                for (int j = 0; j < cls[i].len; j++) if (val[cls[i].vars[j]] == cls[i].pol[j]) sc++;
                sat_cnt[i] = sc;
                if (sc == 0) { unsat_pos[i] = n_unsat; unsat[n_unsat++] = i; }
            }
            for (int step = 0; step < max_steps && !found; step++) {
                if (n_unsat == 0) {
                    #pragma omp critical
                    {
                        if (!found) {
                            found = 1;
                            memcpy(best_out, val, N * sizeof(int));
                        }
                    }
                    break;
                }
                if (n_unsat < min_seen) min_seen = n_unsat;
                int ci = unsat[rng_next(&rng) % n_unsat];
                CClause *c = &cls[ci];
                uint64_t sum_w = 0;
                uint32_t ws[MAXLEN];
                int pick = c->vars[0];
                int zero_brk = -1;
                for (int j = 0; j < c->len; j++) {
                    int v = c->vars[j];
                    int brk = 0;
                    int *list = val[v] ? occ_pos[v] : occ_neg[v];
                    int ln = val[v] ? occ_pos_n[v] : occ_neg_n[v];
                    for (int idx = 0; idx < ln; idx++) if (sat_cnt[list[idx]] == 1) brk++;
                    if (brk == 0) { zero_brk = v; break; }
                    uint32_t w = (brk < 16) ? prob_w[brk] : 1;
                    ws[j] = w;
                    sum_w += w;
                }
                if (zero_brk >= 0) {
                    pick = zero_brk;
                } else {
                    uint64_t r = rng_next(&rng) % sum_w;
                    uint64_t acc = 0;
                    for (int j = 0; j < c->len; j++) {
                        acc += ws[j];
                        if (r < acc) { pick = c->vars[j]; break; }
                    }
                }
                int oldv = val[pick];
                val[pick] = 1 - oldv;
                int *loss = oldv ? occ_pos[pick] : occ_neg[pick];
                int loss_n = oldv ? occ_pos_n[pick] : occ_neg_n[pick];
                for (int idx = 0; idx < loss_n; idx++) {
                    int cidx = loss[idx];
                    if (--sat_cnt[cidx] == 0) { unsat_pos[cidx] = n_unsat; unsat[n_unsat++] = cidx; }
                }
                int *gain = oldv ? occ_neg[pick] : occ_pos[pick];
                int gain_n = oldv ? occ_neg_n[pick] : occ_pos_n[pick];
                for (int idx = 0; idx < gain_n; idx++) {
                    int cidx = gain[idx];
                    if (sat_cnt[cidx]++ == 0) {
                        int pos = unsat_pos[cidx];
                        int last = unsat[--n_unsat];
                        unsat[pos] = last;
                        unsat_pos[last] = pos;
                    }
                }
            }
        }
    }
    return found;
}

int main(void) {
    int targets[][2] = {{16,237},{19,348}};
    int out[MAXV];
    for (int t = 0; t < 2; t++) {
        int k = targets[t][0], n = targets[t][1];
        build(k, n);
        int ok = solve_sls(150, 3000000, out);
        printf("W(3,%d)>%d PROBSAT=%d\n", k, n, ok);
        fflush(stdout);
        if (ok) {
            char fn[256];
            snprintf(fn, sizeof(fn), "/srv/work/msi/034a9c2f/vdw-w319-modular-sat-kernels/scripts/sls_w3_%d.txt", k);
            FILE *fp = fopen(fn, "w");
            for (int i = 0; i < n; i++) fprintf(fp, "%d", out[i]);
            fprintf(fp, "\n");
            fclose(fp);
        }
    }
    return 0;
}
