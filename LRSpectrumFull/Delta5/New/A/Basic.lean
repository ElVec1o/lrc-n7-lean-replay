import LRSpectrumFull.CoveringAtInfinity

/-!
# New.A.Basic: distance-to-integer helpers (LEAN_NEW_A, 2026-12-25)

Vocabulary: `CoveringAtInfinity.nd x = |x - round x|` (distance to the nearest integer).
`Avoids u a b`: the real `u` avoids every integer translate of the open arc `(a, b)` of `R/Z`.
`GoodZD δ y`: `y` lies in some closed `[k + δ, k + 1 - δ]` (the `GoodZ` of `Plan/K6/Defs` at `δ = 1/9`).
-/

open CoveringAtInfinity

namespace Delta5.New.A

lemma nd_add_int (y : ℝ) (k : ℤ) : nd (y + k) = nd y := by
  unfold nd
  rw [round_add_intCast]
  push_cast
  ring_nf

lemma nd_lt_iff {y δ : ℝ} : nd y < δ ↔ ∃ k : ℤ, |y - k| < δ := by
  constructor
  · intro h
    exact ⟨round y, h⟩
  · rintro ⟨k, hk⟩
    exact lt_of_le_of_lt (round_le y k) hk

/-- `u` avoids every integer translate of the open arc `(a, b)`. -/
def Avoids (u a b : ℝ) : Prop := ∀ k : ℤ, ¬ (a + k < u ∧ u < b + k)

lemma le_nd_of_avoids {u a b : ℝ} (hab : 2 / 9 ≤ b - a) (h : Avoids u a b) :
    1 / 9 ≤ nd (u - (a + b) / 2) := by
  by_contra hlt
  push_neg at hlt
  obtain ⟨k, hk⟩ := nd_lt_iff.1 hlt
  apply h k
  rw [abs_lt] at hk
  constructor <;> linarith

/-- integer-shift goodness at level `δ` (`GoodZ` of `Plan/K6/Defs` is `GoodZD (1/9)` up to `8/9 = 1 - 1/9`). -/
def GoodZD (δ y : ℝ) : Prop := ∃ k : ℤ, (k : ℝ) + δ ≤ y ∧ y ≤ (k : ℝ) + 1 - δ

lemma goodZD_of_far {δ y : ℝ} (h : ∀ k : ℤ, δ ≤ |y - k|) : GoodZD δ y := by
  refine ⟨⌊y⌋, ?_, ?_⟩
  · have h1 := h ⌊y⌋
    have h2 := Int.floor_le y
    rw [abs_of_nonneg (by linarith)] at h1
    linarith
  · have h1 := h (⌊y⌋ + 1)
    have h2 := Int.lt_floor_add_one y
    push_cast at h1
    rw [abs_of_neg (by linarith)] at h1
    linarith

lemma not_goodZD_of_near {δ y : ℝ} {k : ℤ} (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2) (h : |y - k| < δ) :
    ¬ GoodZD δ y := by
  rintro ⟨j, h1, h2⟩
  rw [abs_lt] at h
  have a1 : (j : ℝ) < k := by linarith
  have a2 : (k : ℝ) < j + 1 := by linarith
  have b1 : j < k := by exact_mod_cast a1
  have b2 : k < j + 1 := by exact_mod_cast a2
  omega

end Delta5.New.A
