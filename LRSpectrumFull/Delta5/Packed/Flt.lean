import LRSpectrumFull.Delta5.Packed.Lanes

/-!
# Packed.Flt: the lane-wise compare `flt` is exact

If every lane of `X` and `Y` is below `2^127`, lane `l` of `flt X Y` is `2^127` when `X_l < Y_l` and `0` otherwise.
-/

namespace Delta5.Packed

abbrev NL : ℕ := 64

theorem tb1 (i : ℕ) : Nat.testBit 1 i = decide (i = 0) := by
  cases h : Nat.testBit 1 i
  · symm; rw [decide_eq_false_iff_not]; intro e; subst e; simp at h
  · symm; rw [decide_eq_true_iff]; exact Nat.testBit_one_eq_true_iff_self_eq_zero.1 h

theorem HV_pk : HV = pk (fun _ => H) NL := by decide +kernel
theorem ONES_pk : ONES = pk (fun _ => 1) NL := by decide +kernel
theorem H_lt : H < BB := by decide +kernel

/-- the lane hypothesis used by every SWAR lemma -/
def Small (X : ℕ) : Prop := X < BB ^ NL ∧ ∀ l, ln X l < H

theorem flt_ln {X Y : ℕ} (hX : Small X) (hY : Small Y) (l : ℕ) :
    ln (flt X Y) l = if l < NL ∧ ln X l < ln Y l then H else 0 := by
  have eX := eq_pk hX.1
  have eY := eq_pk hY.1
  have hYH : Y + HV = pk (fun l => ln Y l + H) NL := by rw [HV_pk, eY, pk_add, ← eY]
  have hX1 : X + ONES = pk (fun l => ln X l + 1) NL := by rw [ONES_pk, eX, pk_add, ← eX]
  have hsub : Nat.sub (Nat.add Y HV) (Nat.add X ONES) =
      pk (fun l => (ln Y l + H) - (ln X l + 1)) NL := by
    show Y + HV - (X + ONES) = _
    rw [hYH, hX1]; exact pk_sub NL (fun l _ => by have := hX.2 l; omega)
  have hlt : ∀ k, k < NL → (ln Y k + H) - (ln X k + 1) < BB := by
    intro k _
    have h1 := hY.2 k
    have h2 : H + H = BB := by decide +kernel
    exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) (by rw [← h2]; exact Nat.add_lt_add_right h1 _)
  unfold flt
  rw [hsub, ln_land, ln_pk NL hlt l]
  split_ifs with h1 h2 h2
  · rw [HV_pk, ln_pk_of_lt (fun _ _ => H_lt) h1, land_H _ (hlt l h1)]
    have := h2.2
    split_ifs with h3
    · rfl
    · omega
  · rw [HV_pk, ln_pk_of_lt (fun _ _ => H_lt) h1, land_H _ (hlt l h1)]
    have : ¬ ln X l < ln Y l := fun h => h2 ⟨h1, h⟩
    split_ifs with h3
    · omega
    · rfl
  · exact absurd h2.1 h1
  · rw [land_def]; simp

/-- the 0/1 flags -/
theorem f01_ln_of {F : ℕ} (hF : F < BB ^ NL) (hl : ∀ l, ln F l = 0 ∨ ln F l = H) (l : ℕ) :
    ln (f01 F) l = if ln F l = H then 1 else 0 := by
  have hH : H = 2 ^ 127 := by decide +kernel
  have hb : ∀ k j, j < 128 → F.testBit (j + 128 * k) = (decide (j = 127) && decide (ln F k = H)) := by
    intro k j hj
    have := testBit_ln F k j
    rw [decide_eq_true hj, Bool.true_and] at this
    rw [← this]
    rcases hl k with h | h <;> rw [h]
    · have : ln F k ≠ H := by rw [h, hH]; positivity
      simp [this]; exact fun _ e => this (h.trans e)
    · simp only [hH, Nat.testBit_two_pow, decide_true, Bool.and_true]
      by_cases hj' : j = 127 <;> simp [hj', eq_comm]
  apply Nat.eq_of_testBit_eq; intro i
  rw [testBit_ln]
  unfold f01
  rw [shr_def, Nat.testBit_shiftRight]
  by_cases hi : i < 128
  · rw [decide_eq_true hi, Bool.true_and]
    by_cases hi0 : i = 0
    · subst hi0
      rw [show 127 + (0 + 128 * l) = 127 + 128 * l by omega, hb l 127 (by omega)]
      split_ifs with h <;> simp [h]
    · rw [show 127 + (i + 128 * l) = (i - 1) + 128 * (l + 1) by omega, hb (l + 1) (i - 1) (by omega),
        decide_eq_false (show ¬ (i - 1 = 127) by omega), Bool.false_and]
      split_ifs <;> simp [tb1, hi0]
  · rw [decide_eq_false hi, Bool.false_and]
    split_ifs
    · rw [tb1]; simp; omega
    · simp

end Delta5.Packed
