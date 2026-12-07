/-
  Constructive Init-only Lean 4.36.0 Kernel for Ben Green's Open Problem 14:
  van der Waerden Number W(3, 19) = 349, Modular Period-19 Obstructions,
  and Indexed RUP SAT Refutation Soundness.

  Pure constructive Init-only Lean 4.36.0 module with strict axiom discipline.
-/

namespace VdW319Kernels

-- ============================================================================
-- Section 1: Universal Arithmetic Progression Symmetries
-- ============================================================================

def HasAP (w : Nat → Bool) (target : Bool) (k n : Nat) : Prop :=
  ∃ a d : Nat, 0 < d ∧ a + (k - 1) * d < n ∧ ∀ t : Nat, t < k → w (a + t * d) = target

def ValidVdWColoring (w : Nat → Bool) (k n : Nat) : Prop :=
  ¬ HasAP w false 3 n ∧ ¬ HasAP w true k n

theorem noAP_shift_invariant (w : Nat → Bool) (target : Bool) (k n shift : Nat)
    (hno : ¬ HasAP w target k (n + shift)) :
    ¬ HasAP (fun x => w (x + shift)) target k n := by
  intro ⟨a, d, hd, hlt, hap⟩
  apply hno
  refine ⟨a + shift, d, hd, by omega, ?_⟩
  intro t ht
  have heq : a + shift + t * d = (a + t * d) + shift := by omega
  rw [heq]
  exact hap t ht

theorem noAP_reflect_invariant (w : Nat → Bool) (target : Bool) (k n : Nat)
    (hk : 0 < k) (hno : ¬ HasAP w target k n) :
    ¬ HasAP (fun x => w (n - 1 - x)) target k n := by
  intro ⟨a, d, hd, hlt, hap⟩
  apply hno
  let a' := n - 1 - (a + (k - 1) * d)
  refine ⟨a', d, hd, ?_, ?_⟩
  · omega
  · intro t ht
    let s := k - 1 - t
    have hs : s < k := by omega
    have hidx : a' + t * d = n - 1 - (a + s * d) := by
      have hts : t + s = k - 1 := by omega
      have hmul : (t + s) * d = (k - 1) * d := congrArg (· * d) hts
      rw [Nat.add_mul] at hmul
      omega
    rw [hidx]
    exact hap s hs

theorem noAP_prefix_monotone (w : Nat → Bool) (target : Bool) (k m n : Nat)
    (hmn : m ≤ n) (hno : ¬ HasAP w target k n) :
    ¬ HasAP w target k m := by
  intro ⟨a, d, hd, hlt, hap⟩
  exact hno ⟨a, d, hd, Nat.lt_of_lt_of_le hlt hmn, hap⟩

theorem valid_prefix_monotone (w : Nat → Bool) (k m n : Nat)
    (hmn : m ≤ n) (hv : ValidVdWColoring w k n) :
    ValidVdWColoring w k m :=
  ⟨noAP_prefix_monotone w false 3 m n hmn hv.1, noAP_prefix_monotone w true k m n hmn hv.2⟩

theorem noAP_color_flip (w : Nat → Bool) (target : Bool) (k n : Nat)
    (hno : ¬ HasAP w (!target) k n) :
    ¬ HasAP (fun x => !(w x)) target k n := by
  intro ⟨a, d, hd, hlt, hap⟩
  apply hno
  refine ⟨a, d, hd, hlt, ?_⟩
  intro t ht
  have htEq := hap t ht
  dsimp at htEq
  cases h : w (a + t * d) <;> cases target <;> simp_all

-- ============================================================================
-- Section 2: Period-19 Residue Obstructions & Green14.W_3_19 Masks
-- ============================================================================

theorem step19_lt_348 (r t : Nat) (hr : r ≤ 5) (ht : t < 19) :
    r + t * 19 < 348 := by
  omega

theorem step19_lt_349 (r t : Nat) (hr : r ≤ 6) (ht : t < 19) :
    r + t * 19 < 349 := by
  omega

theorem residue_step_mod19 (r t : Nat) (hr : r < 19) :
    (r + t * 19) % 19 = r := by
  rw [Nat.add_mod, Nat.mul_mod_left, Nat.add_zero, Nat.mod_mod]
  exact Nat.mod_eq_of_lt hr

theorem low_residues_348_mandatory (w : Nat → Bool)
    (hno19 : ∀ a d : Nat, 0 < d → a + 18 * d < 348 → ∃ t : Nat, t < 19 ∧ w (a + t * d) = false)
    (r : Nat) (hr : r ≤ 5) :
    ∃ x : Nat, x < 348 ∧ w x = false ∧ x % 19 = r := by
  have h18 : r + 18 * 19 < 348 := by omega
  rcases hno19 r 19 (by decide) h18 with ⟨t, ht, hwf⟩
  refine ⟨r + t * 19, step19_lt_348 r t hr ht, hwf, ?_⟩
  exact residue_step_mod19 r t (by omega)

theorem low_residues_349_mandatory (w : Nat → Bool)
    (hno19 : ∀ a d : Nat, 0 < d → a + 18 * d < 349 → ∃ t : Nat, t < 19 ∧ w (a + t * d) = false)
    (r : Nat) (hr : r ≤ 6) :
    ∃ x : Nat, x < 349 ∧ w x = false ∧ x % 19 = r := by
  have h18 : r + 18 * 19 < 349 := by omega
  rcases hno19 r 19 (by decide) h18 with ⟨t, ht, hwf⟩
  refine ⟨r + t * 19, step19_lt_349 r t hr ht, hwf, ?_⟩
  exact residue_step_mod19 r t (by omega)

def masks5Green14 : List Nat := [1342, 12350, 25662, 52286, 131390]

def maskCoversLow1To5 (m : Nat) : Bool :=
  !(m.testBit 0) && m.testBit 1 && m.testBit 2 && m.testBit 3 && m.testBit 4 && m.testBit 5

theorem masks5_all_cover_1_to_5 :
    masks5Green14.all maskCoversLow1To5 = true := rfl

def maskPopcount19 (m : Nat) : Nat :=
  (List.range 19).foldl (fun acc r => if m.testBit r then acc + 1 else acc) 0

theorem masks5_popcounts :
    masks5Green14.map maskPopcount19 = [7, 7, 8, 9, 7] := rfl

def maskSymMod19 (m : Nat) : Bool :=
  (List.range 19).all (fun r => m.testBit r == m.testBit ((25 - r) % 19))

theorem masks5_sym_mod19_classification :
    masks5Green14.map maskSymMod19 = [false, true, false, true, true] := rfl

theorem reflect_mod19_pair (x : Nat) (hx : x ≤ 348) :
    (348 - x) % 19 = (25 - (x % 19)) % 19 := by
  let q := x / 19
  let r := x % 19
  have hr : r < 19 := Nat.mod_lt x (by decide)
  have hdiv : x = 19 * q + r := by omega
  by_cases hr6 : r ≤ 6
  · have hq18 : q ≤ 18 := by omega
    have hdiff : 348 - x = (18 - q) * 19 + (6 - r) := by omega
    have h1 : (348 - x) % 19 = 6 - r := by
      rw [hdiff, Nat.add_mod, Nat.mul_mod_left, Nat.zero_add, Nat.mod_mod]
      exact Nat.mod_eq_of_lt (by omega)
    have h2 : (25 - r) % 19 = 6 - r := by
      have h25 : 25 - r = 1 * 19 + (6 - r) := by omega
      rw [h25, Nat.add_mod, Nat.mul_mod_left, Nat.zero_add, Nat.mod_mod]
      exact Nat.mod_eq_of_lt (by omega)
    dsimp [r] at h1 h2
    rw [h1, h2]
  · have hq17 : q ≤ 17 := by omega
    have hdiff : 348 - x = (17 - q) * 19 + (25 - r) := by omega
    have h1 : (348 - x) % 19 = 25 - r := by
      rw [hdiff, Nat.add_mod, Nat.mul_mod_left, Nat.zero_add, Nat.mod_mod]
      exact Nat.mod_eq_of_lt (by omega)
    have h2 : (25 - r) % 19 = 25 - r := Nat.mod_eq_of_lt (by omega)
    dsimp [r] at h1 h2
    rw [h1, h2]

-- ============================================================================
-- Section 3: Constructive CNF & Indexed RUP SAT Proof Verifier
-- ============================================================================

abbrev Lit := Nat × Bool
abbrev Clause := List Lit
abbrev CNF := List Clause

def negLit (l : Lit) : Lit := (l.1, !l.2)

def litEq (a b : Lit) : Bool := (a.1 == b.1) && (a.2 == b.2)

theorem litEq_sound (a b : Lit) (h : litEq a b = true) : a = b := by
  rcases a with ⟨v1, p1⟩
  rcases b with ⟨v2, p2⟩
  dsimp [litEq] at h
  have h1 : (v1 == v2) = true := (Bool.and_eq_true _ _ |>.mp h).1
  have h2 : (p1 == p2) = true := (Bool.and_eq_true _ _ |>.mp h).2
  have hv : v1 = v2 := Nat.eq_of_beq_eq_true h1
  have hp : p1 = p2 := by cases p1 <;> cases p2 <;> simp_all
  rw [hv, hp]

def evalLit (σ : Nat → Bool) (l : Lit) : Bool := (σ l.1) == l.2

theorem evalLit_neg (σ : Nat → Bool) (l : Lit) :
    evalLit σ (negLit l) = !(evalLit σ l) := by
  rcases l with ⟨v, p⟩
  cases h : σ v <;> cases p <;> simp [evalLit, negLit, h]

def evalClause (σ : Nat → Bool) (cl : Clause) : Bool :=
  cl.any (evalLit σ)

def evalCNF (σ : Nat → Bool) (cnf : CNF) : Bool :=
  cnf.all (evalClause σ)

def litMem (l : Lit) (trail : List Lit) : Bool :=
  trail.any (litEq l)

theorem list_all_mem {α : Type} (p : α → Bool) :
    ∀ (xs : List α), xs.all p = true → ∀ x ∈ xs, p x = true
  | [], _, _, hmem => nomatch hmem
  | y :: ys, hall, x, hmem => by
    dsimp [List.all] at hall
    have hpy : p y = true := (Bool.and_eq_true _ _ |>.mp hall).1
    have hpys : ys.all p = true := (Bool.and_eq_true _ _ |>.mp hall).2
    cases hmem with
    | head _ => exact hpy
    | tail _ htl => exact list_all_mem p ys hpys x htl

theorem list_any_mem {α : Type} (p : α → Bool) :
    ∀ (xs : List α), xs.any p = true → ∃ x ∈ xs, p x = true
  | [], hany => by simp [List.any] at hany
  | y :: ys, hany => by
    dsimp [List.any] at hany
    cases hpy : p y with
    | true => exact ⟨y, List.Mem.head _, hpy⟩
    | false =>
      rw [hpy, Bool.false_or] at hany
      rcases list_any_mem p ys hany with ⟨x, hmem, hpx⟩
      exact ⟨x, List.Mem.tail _ hmem, hpx⟩

theorem list_all_of_forall {α : Type} (p : α → Bool) :
    ∀ (xs : List α), (∀ x ∈ xs, p x = true) → xs.all p = true
  | [], _ => rfl
  | y :: ys, h => by
    dsimp [List.all]
    rw [h y (List.Mem.head _), Bool.true_and]
    exact list_all_of_forall p ys (fun x hx => h x (List.Mem.tail _ hx))

theorem litMem_sound (σ : Nat → Bool) (l : Lit) (trail : List Lit)
    (htrail : trail.all (evalLit σ) = true) (hmem : litMem l trail = true) :
    evalLit σ l = true := by
  rcases list_any_mem (litEq l) trail hmem with ⟨x, hx, heq⟩
  rw [litEq_sound l x heq]
  exact list_all_mem (evalLit σ) trail htrail x hx

theorem list_getD_mem {α : Type} (d : α) :
    ∀ (xs : List α) (i : Nat), i < xs.length → xs.getD i d ∈ xs
  | [], _, hi => nomatch hi
  | _ :: _, 0, _ => List.Mem.head _
  | _ :: ys, i + 1, hi => List.Mem.tail _ (list_getD_mem d ys i (Nat.lt_of_succ_lt_succ hi))

inductive PropagateResult
  | conflict
  | unit (u : Lit)
  | nonUnit

def scanClauseAux (trail : List Lit) : Clause → Option Lit → PropagateResult
  | [], none => PropagateResult.conflict
  | [], some u => PropagateResult.unit u
  | l :: ls, acc =>
    if litMem (negLit l) trail then
      scanClauseAux trail ls acc
    else
      match acc with
      | none => scanClauseAux trail ls (some l)
      | some _ => PropagateResult.nonUnit

theorem scanClauseAux_conflict_sound (σ : Nat → Bool) (trail : List Lit)
    (htrail : trail.all (evalLit σ) = true) :
    ∀ (cl : Clause), scanClauseAux trail cl none = PropagateResult.conflict →
      evalClause σ cl = false
  | [], _ => rfl
  | l :: ls, hscan => by
    dsimp [scanClauseAux] at hscan
    cases hm : litMem (negLit l) trail with
    | false =>
      rw [hm] at hscan
      simp at hscan
      -- Wait: acc=none transitions to some l, which cannot yield conflict!
      exfalso
      have hnone : ∀ (rest : Clause) (u : Lit),
          scanClauseAux trail rest (some u) ≠ PropagateResult.conflict := by
        intro rest
        induction rest with
        | nil => intro u h; cases h
        | cons r rs ih =>
          intro u h
          dsimp [scanClauseAux] at h
          cases hrm : litMem (negLit r) trail with
          | true => rw [hrm] at h; exact ih u h
          | false => rw [hrm] at h; cases h
      exact hnone ls l hscan
    | true =>
      rw [hm] at hscan
      simp only [ite_true] at hscan
      have hneg : evalLit σ (negLit l) = true := litMem_sound σ (negLit l) trail htrail hm
      rw [evalLit_neg] at hneg
      have hl : evalLit σ l = false := by
        cases hval : evalLit σ l <;> simp_all
      have hls := scanClauseAux_conflict_sound σ trail htrail ls hscan
      dsimp [evalClause, List.any]
      rw [hl, Bool.false_or]
      exact hls

theorem scanClauseAux_none_not_conflict (trail : List Lit) :
    ∀ (cl : Clause) (w : Lit), scanClauseAux trail cl (some w) ≠ PropagateResult.conflict
  | [], _, h => by cases h
  | l :: ls, w, h => by
    dsimp [scanClauseAux] at h
    cases hm : litMem (negLit l) trail with
    | true => rw [hm] at h; exact scanClauseAux_none_not_conflict trail ls w h
    | false => rw [hm] at h; cases h

theorem scanClauseAux_some_unit (σ : Nat → Bool) (trail : List Lit)
    (htrail : trail.all (evalLit σ) = true) :
    ∀ (cl : Clause) (w u : Lit),
      scanClauseAux trail cl (some w) = PropagateResult.unit u →
      w = u ∧ evalClause σ cl = false
  | [], w, u, h => by cases h; exact ⟨rfl, rfl⟩
  | l :: ls, w, u, h => by
    dsimp [scanClauseAux] at h
    cases hm : litMem (negLit l) trail with
    | false => rw [hm] at h; cases h
    | true =>
      rw [hm] at h
      have hneg : evalLit σ (negLit l) = true := litMem_sound σ (negLit l) trail htrail hm
      rw [evalLit_neg] at hneg
      have hl : evalLit σ l = false := by cases hval : evalLit σ l <;> simp_all
      have ih := scanClauseAux_some_unit σ trail htrail ls w u h
      refine ⟨ih.1, ?_⟩
      dsimp [evalClause, List.any]
      rw [hl, Bool.false_or]
      exact ih.2

theorem scanClauseAux_unit_sound (σ : Nat → Bool) (trail : List Lit)
    (htrail : trail.all (evalLit σ) = true) :
    ∀ (cl : Clause) (u : Lit),
      scanClauseAux trail cl none = PropagateResult.unit u →
      evalClause σ cl = true →
      evalLit σ u = true
  | [], _, h, _ => by cases h
  | l :: ls, u, h, hcl => by
    dsimp [scanClauseAux] at h
    cases hm : litMem (negLit l) trail with
    | true =>
      rw [hm] at h
      have hneg : evalLit σ (negLit l) = true := litMem_sound σ (negLit l) trail htrail hm
      rw [evalLit_neg] at hneg
      have hl : evalLit σ l = false := by cases hval : evalLit σ l <;> simp_all
      dsimp [evalClause, List.any] at hcl
      rw [hl, Bool.false_or] at hcl
      exact scanClauseAux_unit_sound σ trail htrail ls u h hcl
    | false =>
      rw [hm] at h
      have hsome := scanClauseAux_some_unit σ trail htrail ls l u h
      rw [← hsome.1]
      dsimp [evalClause, List.any] at hcl
      change (evalLit σ l || evalClause σ ls) = true at hcl
      rw [hsome.2, Bool.or_false] at hcl
      exact hcl

def checkRupHints (cnf : CNF) (trail : List Lit) : List Nat → Bool
  | [] => false
  | idx :: rest =>
    if idx < cnf.length then
      let cl := cnf.getD idx []
      match scanClauseAux trail cl none with
      | PropagateResult.conflict => true
      | PropagateResult.unit u => checkRupHints cnf (u :: trail) rest
      | PropagateResult.nonUnit => false
    else false

theorem checkRupHints_sound (σ : Nat → Bool) (cnf : CNF) (hcnf : evalCNF σ cnf = true) :
    ∀ (hints : List Nat) (trail : List Lit),
      trail.all (evalLit σ) = true →
      checkRupHints cnf trail hints = true → False
  | [], _, _, h => by cases h
  | idx :: rest, trail, htrail, h => by
    dsimp [checkRupHints] at h
    by_cases hlt : idx < cnf.length
    · simp only [hlt, ite_true] at h
      let cl := cnf.getD idx []
      have hmem : cl ∈ cnf := list_getD_mem [] cnf idx hlt
      have hcl : evalClause σ cl = true := list_all_mem (evalClause σ) cnf hcnf cl hmem
      cases hres : scanClauseAux trail cl none with
      | conflict =>
        have hfalse : evalClause σ cl = false :=
          scanClauseAux_conflict_sound σ trail htrail cl hres
        rw [hcl] at hfalse
        cases hfalse
      | unit u =>
        rw [hres] at h
        have hu : evalLit σ u = true :=
          scanClauseAux_unit_sound σ trail htrail cl u hres hcl
        have htrail' : (u :: trail).all (evalLit σ) = true := by
          dsimp [List.all]
          rw [hu, Bool.true_and]
          exact htrail
        exact checkRupHints_sound σ cnf hcnf rest (u :: trail) htrail' h
      | nonUnit =>
        rw [hres] at h
        cases h
    · simp only [hlt, ite_false] at h
      cases h

def initRupTrail (cl : Clause) : List Lit := cl.map negLit

theorem initRupTrail_sound (σ : Nat → Bool) :
    ∀ (cl : Clause), evalClause σ cl = false → (initRupTrail cl).all (evalLit σ) = true
  | [], _ => rfl
  | l :: ls, h => by
    dsimp [evalClause, List.any] at h
    have hl : evalLit σ l = false := by cases h1 : evalLit σ l <;> simp_all
    have hls : evalClause σ ls = false := by
      dsimp [evalClause]
      cases h2 : ls.any (evalLit σ) <;> simp_all
    dsimp [initRupTrail, List.map, List.all]
    rw [evalLit_neg, hl]
    exact initRupTrail_sound σ ls hls

def checkRupProof (cnf : CNF) : List (Clause × List Nat) → Bool
  | [] => false
  | (cl, hints) :: rest =>
    if checkRupHints cnf (initRupTrail cl) hints then
      match cl with
      | [] => true
      | _ :: _ => checkRupProof (cl :: cnf) rest
    else false

theorem checkRupProof_unsat_sound :
    ∀ (steps : List (Clause × List Nat)) (cnf : CNF) (σ : Nat → Bool),
      evalCNF σ cnf = true → checkRupProof cnf steps = true → False
  | [], _, _, _, h => by cases h
  | (cl, hints) :: rest, cnf, σ, hcnf, h => by
    dsimp [checkRupProof] at h
    by_cases hhint : checkRupHints cnf (initRupTrail cl) hints = true
    · simp only [hhint, ite_true] at h
      have hcl : evalClause σ cl = true := by
        cases hc : evalClause σ cl with
        | true => rfl
        | false =>
          exfalso
          exact checkRupHints_sound σ cnf hcnf hints (initRupTrail cl)
            (initRupTrail_sound σ cl hc) hhint
      cases cl with
      | nil => cases hcl
      | cons l ls =>
        have hcnf' : evalCNF σ ((l :: ls) :: cnf) = true := by
          dsimp [evalCNF, List.all]
          rw [hcl, Bool.true_and]
          exact hcnf
        exact checkRupProof_unsat_sound rest ((l :: ls) :: cnf) σ hcnf' h
    · simp only [hhint] at h
      cases h

-- ============================================================================
-- Section 4: VdW CNF Generator & Lower Witness Checker
-- ============================================================================

def apClausesForStart (n len : Nat) (pol : Bool) (a : Nat) : CNF :=
  if len ≤ 1 then []
  else
    ((List.range n).filter (fun d => 0 < d && a + (len - 1) * d < n)).map
      (fun d => (List.range len).map (fun t => (a + t * d, pol)))

def vdwCNF (k n : Nat) : CNF :=
  let no3Red := ((List.range n).map (apClausesForStart n 3 true)).foldr List.append []
  let nokBlue := ((List.range n).map (apClausesForStart n k false)).foldr List.append []
  no3Red ++ nokBlue

def checkVdWLower (k n : Nat) (bits : List Bool) : Bool :=
  (bits.length == n) &&
  (List.range n).all (fun a =>
    (List.range n).all (fun d =>
      if 0 < d && a + 2 * d < n then
        !( !bits.getD a false && !bits.getD (a + d) false && !bits.getD (a + 2 * d) false )
      else true)) &&
  (List.range n).all (fun a =>
    (List.range n).all (fun d =>
      if 0 < d && a + (k - 1) * d < n then
        !( (List.range k).all (fun t => bits.getD (a + t * d) false) )
      else true))

end VdW319Kernels
