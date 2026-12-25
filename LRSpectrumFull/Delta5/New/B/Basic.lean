/-
  Delta5/New/B/Basic: shared vocabulary for the LEAN_NEW_B seat (2026-12-25).

  `nd x = |x - round x|` (distance to the nearest integer; identical to `CoveringAtInfinity.nd`),
  `Good δ u` (identical by definition to `LonelyTime.Good δ u`), and `LonelyAt δ z t`
  (identical by definition to `Delta5.WorstTime.LonelyAt`: base runner of speed 1 plus the
  speeds `z`).  Kept self-contained (Mathlib only) so that nothing here forces a rebuild of
  the project tree.

  Main lemmas: `nd_le_add` (1-Lipschitz), `nd_add_int`, `nd_neg`, `nd_int_sub`,
  `le_nd_of_mem` (a point of `[δ, 1-δ]` is good), `dirichlet` (Lemma D of WOW_C).
-/
import Mathlib

namespace Delta5.NewB

/-- Distance to the nearest integer. -/
noncomputable def nd (x : ℝ) : ℝ := |x - round x|

/-- `u` is good at level `δ` (same as `LonelyTime.Good`). -/
def Good (δ u : ℝ) : Prop := δ ≤ nd u

/-- `t` is a lonely time of `z` at level `δ`, base runner of speed 1 included
(same as `Delta5.WorstTime.LonelyAt`). -/
def LonelyAt (δ : ℝ) {d : ℕ} (z : Fin d → ℝ) (t : ℝ) : Prop :=
  Good δ t ∧ ∀ i, Good δ (t * z i)

lemma nd_nonneg (x : ℝ) : 0 ≤ nd x := abs_nonneg _

lemma nd_le_sub_int (x : ℝ) (k : ℤ) : nd x ≤ |x - k| := round_le x k

/-- `nd` is 1-Lipschitz. -/
lemma nd_le_add (x y : ℝ) : nd y ≤ nd x + |y - x| := by
  calc nd y ≤ |y - (round x : ℝ)| := round_le y (round x)
    _ = |(y - x) + (x - round x)| := by rw [show y - (round x : ℝ) = (y - x) + (x - round x) by ring]
    _ ≤ |y - x| + |x - round x| := abs_add_le _ _
    _ = nd x + |y - x| := by unfold nd; ring

lemma nd_add_int_le (x : ℝ) (k : ℤ) : nd (x + k) ≤ nd x := by
  have h := nd_le_sub_int (x + k) (round x + k)
  push_cast at h
  rw [show x + (k : ℝ) - ((round x : ℝ) + k) = x - round x by ring] at h
  exact h

lemma nd_add_int (x : ℝ) (k : ℤ) : nd (x + k) = nd x := by
  refine le_antisymm (nd_add_int_le x k) ?_
  have h := nd_add_int_le (x + k) (-k)
  push_cast at h
  rw [show x + (k : ℝ) + -(k : ℝ) = x by ring] at h
  exact h

lemma nd_neg_le (x : ℝ) : nd (-x) ≤ nd x := by
  have h := nd_le_sub_int (-x) (-round x)
  push_cast at h
  rw [show -x - -(round x : ℝ) = -(x - round x) by ring, abs_neg] at h
  exact h

lemma nd_neg (x : ℝ) : nd (-x) = nd x := by
  refine le_antisymm (nd_neg_le x) ?_
  have h := nd_neg_le (-x)
  rwa [neg_neg] at h

lemma nd_int_sub (k : ℤ) (x : ℝ) : nd ((k : ℝ) - x) = nd x := by
  rw [show (k : ℝ) - x = -x + k by ring, nd_add_int, nd_neg]

lemma nd_le_self {t : ℝ} (ht : 0 ≤ t) : nd t ≤ t := by
  have h := nd_le_sub_int t 0
  simpa [abs_of_nonneg ht] using h

/-- A point of `[δ, 1 - δ]` (with `δ > 0`) is good. -/
lemma le_nd_of_mem {δ x : ℝ} (hδ : 0 < δ) (h1 : δ ≤ x) (h2 : x ≤ 1 - δ) : δ ≤ nd x := by
  unfold nd
  rw [abs_sub_round_eq_min, Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]
  exact le_min h1 (by linarith)

/-- A time in `[0, δ)` is bad for the base runner. -/
lemma not_good_of_lt {δ t : ℝ} (h0 : 0 ≤ t) (h : t < δ) : ¬ Good δ t := by
  intro hg
  exact absurd (lt_of_le_of_lt (nd_le_self h0) h) (not_lt.mpr hg)

/-- Lemma D (Dirichlet): if `δ > 1/(M+1)`, every `u` has some `j ∈ [1, M]` with `nd (j u) < δ`. -/
theorem dirichlet {M : ℕ} (hM : 0 < M) {δ : ℝ} (hδ : 1 / ((M : ℝ) + 1) < δ) (u : ℝ) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ M ∧ nd ((j : ℝ) * u) < δ := by
  obtain ⟨k, hk0, hkM, h⟩ := Real.exists_nat_abs_mul_sub_round_le u hM
  exact ⟨k, hk0, hkM, lt_of_le_of_lt h hδ⟩

end Delta5.NewB
