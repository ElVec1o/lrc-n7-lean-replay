import LRSpectrumFull.CoveringAtInfinity

/-!
# Plan.K6.Defs — vocabulary and target statements for `N_7 ≤ 2` at `K = 6`

Design skeleton (LEAN_PLAN_K6, 2026-12-24).  Statements only: every "theorem" is a `def … : Prop`;
there is no `sorry` and no `axiom`.  Stand-alone: imports only `CoveringAtInfinity` (`K`, `KRounds`,
`Covered`, `delta`).

`K = 6`: exactly one of the seven speeds is below 8 (sorted: `z_1 < 8 ≤ z_2`).  `δ = 1/9`, two rounds,
`R = [1/9, 8/9] ∪ [10/9, 17/9]`.
-/

open CoveringAtInfinity

namespace Delta5.Plan.K6

/-- `x` is good at time `t`: `t x ∈ K(1/9)` (for `t, x ≥ 0` this is `‖t x‖ ≥ 1/9`). -/
def Good (t x : ℝ) : Prop := t * x ∈ K (1 / 9)

/-- integer-shift version, for phase statements whose arguments may be negative. -/
def GoodZ (y : ℝ) : Prop := ∃ k : ℤ, (k : ℝ) + 1 / 9 ≤ y ∧ y ≤ (k : ℝ) + 8 / 9

/-- `t ∈ R`. -/
def InR (t : ℝ) : Prop := t ∈ KRounds 2 (1 / 9)

/-- lap `M` of the unit runner (closed). -/
def Lap (M : ℤ) (τ : ℝ) : Prop := (M : ℝ) + 1 / 9 ≤ τ ∧ τ ≤ (M : ℝ) + 8 / 9

/-- N7K4 convention: `u 0 = 1` is the clock, `1 ≤ u 1 ≤ … ≤ u 7`. -/
def Sorted7 (u : ℕ → ℝ) : Prop :=
  u 0 = 1 ∧ 1 ≤ u 1 ∧ ∀ i, 1 ≤ i → i < 7 → u i ≤ u (i + 1)

/-- identical to `Delta5.N7K4.Hit 9` up to `((9:ℕ):ℝ) = 9` (bridge lemma: one `norm_num`). -/
def Hit9 (u : ℕ → ℝ) : Prop := ∃ t, InR t ∧ ∀ i, i ≤ 7 → Good t (u i)

/-- the `K = 6` zone. -/
def ZoneK6 (u : ℕ → ℝ) : Prop := Sorted7 u ∧ u 1 < 8 ∧ 8 ≤ u 2

/-- sorted form of the goal. -/
def K6 : Prop := ∀ u, ZoneK6 u → Hit9 u

/-- the two sub-zones: the settled-input one (`z_1 < 11/2`) and the unrun one (`11/2 ≤ z_1 < 8`). -/
def K6lo : Prop := ∀ u, ZoneK6 u → u 1 < 11 / 2 → Hit9 u
def K6hi : Prop := ∀ u, ZoneK6 u → 11 / 2 ≤ u 1 → Hit9 u

/-- final form, in the `Fin 7` vocabulary of `N7K4.K4_final`. -/
def K6_final_stmt : Prop :=
  ∀ z : Fin 7 → ℝ, (∀ i, 1 ≤ z i) → (Finset.univ.filter (fun i => z i < 8)).card = 1 →
    Covered 2 (delta 7) z

/-! ## Statements about six runners (unit runner + five faster) -/

/-- `U(6; L)`: for all `v_2..v_6 ≥ 1` some lap `M ∈ L` of the unit runner has a time good for all five.
(Unsorted on purpose: the box-tree checker proves the sorted version, `unsort` is ~20 lines.) -/
def U6 (L : List ℤ) : Prop :=
  ∀ v : Fin 5 → ℝ, (∀ i, 1 ≤ v i) → ∃ M ∈ L, ∃ τ, Lap M τ ∧ ∀ i, Good τ (v i)

/-- phase statement `St(m; D)`, `D = [(j, κ)]`: base runner at `κ + s`, runner `i` at `j X_i + w_i (κ + s)`. -/
def StPhase (m : ℕ) (D : List (ℤ × ℤ)) : Prop :=
  ∀ w X : Fin (m - 1) → ℝ, (∀ i, 1 ≤ w i) →
    ∃ p ∈ D, ∃ s : ℝ, 1 / 9 ≤ s ∧ s ≤ 8 / 9 ∧ ∀ i, GoodZ ((p.1 : ℝ) * X i + w i * ((p.2 : ℝ) + s))

/-- Lemma NC (multiple-of-5 lemma, K6_FABLE PROOFS §3): a five-runner list without a multiple of 5 is false.
Not needed by `K6_final`; it is the reason the allow list is a typed hypothesis (`BoxTree.Valid`). ~35 lines. -/
def LemmaNC_stmt : Prop :=
  ∀ D : List (ℤ × ℤ), (∀ p ∈ D, ¬ (5 : ℤ) ∣ p.1) → ¬ StPhase 5 D

/-- `Γ(Y)` membership of a time interval: the clock and every `y ∈ [y0, y1]` are good on all of `[a, b]`. -/
def GammaIv (y0 y1 a b : ℝ) : Prop :=
  ∀ t, a ≤ t → t ≤ b → InR t ∧ ∀ y, y0 ≤ y → y ≤ y1 → Good t y

end Delta5.Plan.K6
