import LRSpectrumFull.CoveringAtInfinity

/-!
# Plan.All.Route: the semantic statements of the K = 5, 6, 7 routes (statements only)

Design skeleton (LEAN_PLAN_ALL, 2026-12-24). Every object here is a `def ... : Prop`; nothing is assumed,
nothing is proved, no sorry. Each `Prop` is the `Sem` target of one leaf kind or one hand lemma of the plan
(PLAN.md section 2). δ = 1/9 throughout (`delta 7 = 1/9`). Speeds sorted, `w 0 = z_1`.
-/

open CoveringAtInfinity

namespace Delta5.Plan.All

/-- St(m; l) (PHASE_FABLE PROOFS): for all `1 = v_0 ≤ … ≤ v_{m-1}` and real phases `X`, some entry
`(j, κ) ∈ l` and `τ ∈ [κ + 1/9, κ + 8/9]` keep every runner `i ≥ 1` at distance `≥ 1/9`.
The base runner `v_0 = 1` is implicit, so the free runners are indexed by `Fin (m - 1)`
(fixed 2026-12-25: the earlier `Fin m` also quantified the base runner, which made
`St 4 [(1,0)]` false, see LEAN_NEW_A `routeSt_four_false`). -/
def St (m : ℕ) (l : List (ℕ × ℤ)) : Prop :=
  ∀ v X : Fin (m - 1) → ℝ, (∀ i, 1 ≤ v i) → Monotone v →
    ∃ e ∈ l, ∃ τ : ℝ, (e.2 : ℝ) + 1 / 9 ≤ τ ∧ τ ≤ (e.2 : ℝ) + 8 / 9 ∧
      ∀ i : Fin (m - 1), 1 / 9 ≤ nd ((e.1 : ℝ) * X i + τ * v i)

/-- U(6; L) (K6_OPUS): lap statement, five free runners `v_2..v_6 ≥ 1`. -/
def U6 (L : List ℕ) : Prop :=
  ∀ v : Fin 5 → ℝ, (∀ i, 1 ≤ v i) →
    ∃ M ∈ L, ∃ τ : ℝ, (M : ℝ) + 1 / 9 ≤ τ ∧ τ ≤ (M : ℝ) + 8 / 9 ∧ ∀ i, 1 / 9 ≤ nd (τ * v i)

/-- the list S7 of LEMMAS_REF section 4 -/
def S7 : List (ℕ × ℤ) :=
  [(1, 0), (2, 0), (3, 0), (4, 0), (5, -2), (6, -4), (1, 1), (2, 1), (3, 1), (2, -1), (3, -1), (4, -1), (7, -6)]

/-- the list {2..6} × {0} of Lemma U -/
def L26 : List (ℕ × ℤ) := [(2, 0), (3, 0), (4, 0), (5, 0), (6, 0)]

/-- the target on sorted speeds, restricted to a region `R` -/
def CovOn (R : (Fin 7 → ℝ) → Prop) : Prop :=
  ∀ w : Fin 7 → ℝ, Monotone w → (∀ i, 1 ≤ w i) → R w → Covered 2 (delta 7) w

/-- tile T3 (Lemma U, hand proof, input `St 6 L26` certified EXACT by SMALL_FIXES_2) -/
def LemmaU : Prop :=
  St 6 L26 → CovOn (fun w => 31 / 4 ≤ w 0 ∧ 59 / 5 * w 0 ≤ w 1)

/-- tile T4 (S7 coverage lemma, hand proof; input `St 7 S7` is the K = 7 certificate) -/
def S7Coverage : Prop :=
  St 7 S7 → CovOn (fun w => 11 / 2 ≤ w 0 ∧ w 1 ≤ 59 / 5 * w 0)

/-- tile T5 upper part (slab Lemma U, 5 EXACT leaves) -/
def SlabU : Prop :=
  St 6 L26 → CovOn (fun w => 11 / 2 ≤ w 0 ∧ w 0 ≤ 31 / 4 ∧ 60 * w 0 ≤ w 1)

/-- tile P_U' (open): `11/2 ≤ z_1 ≤ 31/4`, `59/5 z_1 ≤ z_2 ≤ 60 z_1` -/
def PU' : Prop :=
  CovOn (fun w => 11 / 2 ≤ w 0 ∧ w 0 ≤ 31 / 4 ∧ 59 / 5 * w 0 ≤ w 1 ∧ w 1 ≤ 60 * w 0)

/-- what a HULL leaf asserts: one exact rational time `t` covers a box `lo ≤ w ≤ hi` -/
def HullLeaf (lo hi : Fin 7 → ℚ) (t : ℚ) : Prop :=
  (t : ℝ) ∈ KRounds 2 (delta 7) ∧
    ∀ w : Fin 7 → ℝ, (∀ i, (lo i : ℝ) ≤ w i ∧ w i ≤ hi i) → ∀ i, (t : ℝ) * w i ∈ K (delta 7)

/-- the regions of the plan's case split for K ≥ 5, below `z_1 = 11/2` (the unit frame) -/
def UnitFrame (k : ℕ) : Prop :=
  CovOn (fun w => w 0 < 11 / 2 ∧ (Finset.univ.filter (fun i => 8 ≤ w i)).card = k)

/-- K = 7 means `z_1 ≥ 8 > 31/4`, so the whole case lies in tiles T3 and T4: no unit frame, no slab, no P_U'. -/
def K7Route : Prop :=
  LemmaU ∧ S7Coverage ∧ St 6 L26 ∧ St 7 S7

end Delta5.Plan.All
