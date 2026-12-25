import LRSpectrumFull.Delta5.New.A.ThreeFree

/-!
# New.A.StWindow: consequences of WOW_B Theorem 1 in the project's phase vocabulary

* `st4_window`        : WOW_B Corollary 2(a): `St(4; {(j, κ)})` is TRUE for every single entry, at δ = 1/9.
                        Stated with `StPhase`, whose body is copied verbatim from `Delta5.Plan.K6.StPhase`
                        (`Plan/K6/Defs.lean`; that module is not built, so it is not imported; once both are
                        built the bridge is `Iff.rfl`).
* `st4_false_eighth`  : WOW_B Proposition 6(b) at δ = 1/8: `St(4; {(1, 0)})` is FALSE (explicit speeds
                        `1, 1, 8/5` and phases), in the level-δ version `StPhaseD` of the same statement.
* `five_cover`, `five_cover_all` : WOW_B Proposition 5 (free form): five free runners of period 1 and phases
                        `0, 1/5, …, 4/5` cover all of `R`; so `L_5 = ∞`.
* `routeSt_four_false`: a defect report. `Delta5.Plan.All.St` (`Plan/All/Route.lean`, body copied here as
                        `RouteSt`) quantifies the distance condition over ALL `i : Fin m`, including the base
                        runner `i = 0` with a free speed `v 0 ≥ 1` and a free phase `X 0`. As written,
                        `St 4 [(1, 0)]` is FALSE (four speed-1 runners cover a whole window). The intended
                        statement is `StPhase` (base runner of speed 1 and phase 0, `m - 1` other runners).
-/

open CoveringAtInfinity

namespace Delta5.New.A

/-- body identical to `Delta5.Plan.K6.GoodZ` -/
def GoodZ (y : ℝ) : Prop := ∃ k : ℤ, (k : ℝ) + 1 / 9 ≤ y ∧ y ≤ (k : ℝ) + 8 / 9

/-- body identical to `Delta5.Plan.K6.StPhase` -/
def StPhase (m : ℕ) (D : List (ℤ × ℤ)) : Prop :=
  ∀ w X : Fin (m - 1) → ℝ, (∀ i, 1 ≤ w i) →
    ∃ p ∈ D, ∃ s : ℝ, 1 / 9 ≤ s ∧ s ≤ 8 / 9 ∧ ∀ i, GoodZ ((p.1 : ℝ) * X i + w i * ((p.2 : ℝ) + s))

/-- the same statement at level `δ` -/
def StPhaseD (δ : ℝ) (m : ℕ) (D : List (ℤ × ℤ)) : Prop :=
  ∀ w X : Fin (m - 1) → ℝ, (∀ i, 1 ≤ w i) →
    ∃ p ∈ D, ∃ s : ℝ, δ ≤ s ∧ s ≤ 1 - δ ∧ ∀ i, GoodZD δ ((p.1 : ℝ) * X i + w i * ((p.2 : ℝ) + s))

/-- body identical to `Delta5.Plan.All.St` (see the module doc: as written it is false for `m = 4`). -/
def RouteSt (m : ℕ) (l : List (ℕ × ℤ)) : Prop :=
  ∀ v X : Fin m → ℝ, (∀ i, 1 ≤ v i) → Monotone v →
    ∃ e ∈ l, ∃ τ : ℝ, (e.2 : ℝ) + 1 / 9 ≤ τ ∧ τ ≤ (e.2 : ℝ) + 8 / 9 ∧
      ∀ i : Fin m, 1 / 9 ≤ nd ((e.1 : ℝ) * X i + τ * v i)

lemma goodZ_of_far {y : ℝ} (h : ∀ k : ℤ, 1 / 9 ≤ |y - k|) : GoodZ y := by
  obtain ⟨k, h1, h2⟩ := goodZD_of_far h
  exact ⟨k, h1, by linarith⟩

/-- a phase runner `c + w s` (speed `w > 0`) near an integer is a bad point of the free runner
`(1/w, -c/w)` in the variable `s`. -/
lemma bad_of_near {w c s : ℝ} (hw : 0 < w) {k : ℤ} (h : |c + w * s - k| < 1 / 9) :
    Bad (1 / w) (-c / w) s := by
  refine ⟨k, ?_⟩
  have e : s - -c / w - k * (1 / w) = (c + w * s - k) / w := by field_simp; ring
  have e2 : 1 / w / 9 = (1 / 9) / w := by ring
  rw [e, e2, abs_div, abs_of_pos hw, div_lt_div_iff_of_pos_right hw]
  exact h

/-- **WOW_B Corollary 2(a)**: `St(4; {(j, κ)})` holds for every single window, at δ = 1/9. -/
theorem st4_window (j κ : ℤ) : StPhase 4 [(j, κ)] := by
  intro w X hw
  refine ⟨(j, κ), List.mem_singleton_self _, ?_⟩
  have hwpos : ∀ i, 0 < w i := fun i => by linarith [hw i]
  obtain ⟨s, hs1, hs2, hs⟩ := three_free (fun i => 1 / w i)
    (fun i => -((j : ℝ) * X i + w i * κ) / w i) (fun i => by have := hwpos i; positivity)
    (fun i => by rw [div_le_one (hwpos i)]; exact hw i) (a := 1 / 9) (b := 8 / 9) (by norm_num)
  refine ⟨s, hs1, hs2, fun i => goodZ_of_far (fun k => ?_)⟩
  by_contra hk
  push_neg at hk
  apply hs i
  refine bad_of_near (hwpos i) (k := k) ?_
  have e : (j : ℝ) * X i + w i * κ + w i * s = (j : ℝ) * X i + w i * ((κ : ℝ) + s) := by ring
  rw [e]
  exact hk

/-- **WOW_B Proposition 6(b) at δ = 1/8**: `St(4; {(1, 0)})` is false. Speeds `1, 1, 8/5`; the bad arcs
(in `s`) `(31/128, 63/128)`, `(125/256, 189/256)`, `(7/64, 17/64)`, `(47/64, 57/64)` cover `[1/8, 7/8]`. -/
theorem st4_false_eighth : ¬ StPhaseD (1 / 8) 4 [(1, 0)] := by
  intro h
  obtain ⟨p, hp, s, hs1, hs2, hg⟩ := h ![1, 1, 8 / 5] ![-47 / 128, -157 / 256, -3 / 10]
    (by intro i; fin_cases i <;> norm_num)
  rw [List.mem_singleton] at hp
  subst hp
  have g0 : GoodZD (1 / 8) (((1 : ℤ) : ℝ) * (-47 / 128) + 1 * (((0 : ℤ) : ℝ) + s)) := hg 0
  have g1 : GoodZD (1 / 8) (((1 : ℤ) : ℝ) * (-157 / 256) + 1 * (((0 : ℤ) : ℝ) + s)) := hg 1
  have g2 : GoodZD (1 / 8) (((1 : ℤ) : ℝ) * (-3 / 10) + 8 / 5 * (((0 : ℤ) : ℝ) + s)) := hg 2
  rcases lt_or_ge s (34 / 128) with c1 | c1
  · exact not_goodZD_of_near (k := 0) (by norm_num) (by norm_num)
      (by rw [abs_lt]; push_cast; constructor <;> linarith) g2
  rcases lt_or_ge s (63 / 128) with c2 | c2
  · exact not_goodZD_of_near (k := 0) (by norm_num) (by norm_num)
      (by rw [abs_lt]; push_cast; constructor <;> linarith) g0
  rcases lt_or_ge s (377 / 512) with c3 | c3
  · exact not_goodZD_of_near (k := 0) (by norm_num) (by norm_num)
      (by rw [abs_lt]; push_cast; constructor <;> linarith) g1
  · exact not_goodZD_of_near (k := 1) (by norm_num) (by norm_num)
      (by rw [abs_lt]; push_cast; constructor <;> linarith) g2

/-- **WOW_B Proposition 5 (free form)**: the five runners `(1, r/5)`, `r = 0..4`, cover every real. -/
theorem five_cover (y : ℝ) : ∃ r : ℤ, 0 ≤ r ∧ r < 5 ∧ Bad 1 ((r : ℝ) / 5) y := by
  have hm := abs_sub_round (5 * y)
  refine ⟨round (5 * y) % 5, Int.emod_nonneg _ (by norm_num), Int.emod_lt_of_pos _ (by norm_num),
    round (5 * y) / 5, ?_⟩
  have hdm := Int.emod_add_ediv (round (5 * y)) 5
  have hR : ((round (5 * y) % 5 : ℤ) : ℝ) + 5 * ((round (5 * y) / 5 : ℤ) : ℝ) = (round (5 * y) : ℝ) := by
    exact_mod_cast hdm
  rw [abs_le] at hm
  rw [abs_lt]
  constructor <;> linarith

/-- `L_5 = ∞`: five free runners (periods in `(0,1]`) whose bad sets cover `R`. -/
theorem five_cover_all : ∃ p θ : Fin 5 → ℝ, (∀ i, 0 < p i ∧ p i ≤ 1) ∧ ∀ y, ∃ i, Bad (p i) (θ i) y := by
  refine ⟨fun _ => 1, fun i => ((i : ℕ) : ℝ) / 5, fun _ => ⟨by norm_num, le_rfl⟩, fun y => ?_⟩
  obtain ⟨r, hr0, hr5, hb⟩ := five_cover y
  refine ⟨⟨r.toNat, by omega⟩, ?_⟩
  have : ((r.toNat : ℕ) : ℝ) = (r : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hr0
  simp only
  rw [this]
  exact hb

/-- **Defect report**: `Delta5.Plan.All.St 4 [(1, 0)]`, as written, is false. -/
theorem routeSt_four_false : ¬ RouteSt 4 [(1, 0)] := by
  intro h
  obtain ⟨e, he, τ, h1, h2, hg⟩ := h (fun _ => 1) ![-5 / 24, -5 / 12, -5 / 8, -5 / 6]
    (fun _ => le_rfl) monotone_const
  rw [List.mem_singleton] at he
  subst he
  push_cast at h1 h2
  have g0 : 1 / 9 ≤ nd (((1 : ℕ) : ℝ) * (-5 / 24) + τ * 1) := hg 0
  have g1 : 1 / 9 ≤ nd (((1 : ℕ) : ℝ) * (-5 / 12) + τ * 1) := hg 1
  have g2 : 1 / 9 ≤ nd (((1 : ℕ) : ℝ) * (-5 / 8) + τ * 1) := hg 2
  have g3 : 1 / 9 ≤ nd (((1 : ℕ) : ℝ) * (-5 / 6) + τ * 1) := hg 3
  have near : ∀ y : ℝ, |y - ((0 : ℤ) : ℝ)| < 1 / 9 → ¬ (1 / 9 ≤ nd y) := fun y hy hle =>
    absurd (nd_lt_iff.2 ⟨0, hy⟩) (not_lt.2 hle)
  rcases lt_or_ge τ (45 / 144) with c1 | c1
  · exact near _ (by rw [abs_lt]; push_cast; constructor <;> linarith) g0
  rcases lt_or_ge τ (75 / 144) with c2 | c2
  · exact near _ (by rw [abs_lt]; push_cast; constructor <;> linarith) g1
  rcases lt_or_ge τ (105 / 144) with c3 | c3
  · exact near _ (by rw [abs_lt]; push_cast; constructor <;> linarith) g2
  · exact near _ (by rw [abs_lt]; push_cast; constructor <;> linarith) g3

end Delta5.New.A
