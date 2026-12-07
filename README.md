# Green's Open Problem 14 — Modular Period-19 & RUP SAT Kernels for $W(3, 19) = 349$

Constructive (`Init`-only) Lean 4.36.0 formalization, AST-pure zero-float exact-$\mathbb{Z}/\mathbb{Q}$ & SAT/DRAT verification, 61-test adversarial suite, and LaTeX monograph targeting **Ben Green's Open Problem 14** (`Green14.W_3_19`: $W(3, 19) = 349$ in `lefttosolve-knowledge-hub`).

## Key Verified Results

1. **Constructive Lean 4.36.0 (`Init`-only, zero `Classical.choice`, zero `sorryAx`):**
   - [lean/VdW319Kernels.lean](lean/VdW319Kernels.lean) formalizes universal AP shift/reflection/color-flip/prefix invariances, period-19 residue forcing (`low_residues_348_mandatory` forcing $r \in \{0..5\}$, `low_residues_349_mandatory` forcing $r \in \{0..6\}$), the exact modular reflection law `(348 - x) % 19 = (25 - (x % 19)) % 19` (`reflect_mod19_pair`), symmetry classification of all five `Green14.W_3_19` masks `[1342, 12350, 25662, 52286, 131390]`, and a sound indexed RUP SAT proof checker (`checkRupProof_unsat_sound`).
   - [lean/VdW319Certs.lean](lean/VdW319Certs.lean) compiles universal kernel RUP UNSAT proofs for $W(3,3) \le 9$, $W(3,4) \le 18$, and $W(3,5) \le 22$, alongside lower-bound kernel witnesses for $W(3,3) > 8$ through $W(3,12) > 134$. Every theorem verifies cleanly with `#print axioms` (`[]`, `[propext]`, or `[propext, Quot.sound]`).

2. **AST-Pure Zero-Float Verification (`C01–C16`, `MANIFEST.json`):**
   - [scripts/verify_vdw_w319.py](scripts/verify_vdw_w319.py) verifies `15` extremal lower-bound colorings ($k \in \{3..15, 17, 18\}$ up to $n=311$, zero 3-APs in Red and zero $k$-APs in Blue), `3` Lean-embedded RUP refutations ($16, 49, 124$ steps), `60/60` 1-bit rigidity mutations, exact clause counts up to $W(3,19)=349$ (`30,276` 3-AP + `3,211` 19-AP = `33,487` clauses), and impossibility of pure periodic colorings for periods $3 \le q \le 18$.
   - Complete DRAT UNSAT refutations via `Cadical195` close all `5` period-19 bitmasks of `Green14.W_3_19` (`R3.H3` and open `R3.H4`): `1342` (`52,324` lines), `12350` (`48,789`), `25662` (`122,387`), **`52286` (`1,311,450` lines)**, and `131390` (`50,015`).
   - Exact palindromic symmetry phase transition across $3 \le k \le 19$: strict palindromic extremal colorings exist exclusively at $k \in \{3, 9, 12, 17, 18\}$.

## Repository Structure

- `lean/VdW319Kernels.lean`, `lean/VdW319Certs.lean` — Constructive Lean 4.36.0 kernels & certificates
- `scripts/verify_vdw_w319.py` — AST-pure exact-$\mathbb{Z}/\mathbb{Q}$ & DRAT generator (`C01–C16` + `MANIFEST.json`)
- `scripts/walksat_w319.c` — OpenMP ProbSAT/WalkSAT witness solver
- `scripts/generate_figures.py` — 300-DPI figure suite from `certificates/*.json`
- `tests/test_adversarial.py` — 61 adversarial checks (`61 passed in 0.15s`)
- `certificates/`, `figures/`, `paper/main.tex`, `paper/main.pdf`
