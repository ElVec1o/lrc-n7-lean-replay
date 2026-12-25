import Mathlib
import LRSpectrumFull.Delta5.Packed.S6C
import LRSpectrumFull.Delta5.N7K4.Leaf3

/-!
# Packed.S6D: the interval-arithmetic algebra
-/

open Delta5.N7K4 (Rel)

namespace Delta5.Packed

theorem rel_row (D Kf mi mj : ℕ) (hD : 3 ≤ D) (hK : 0 < Kf) (zi zj W : ℝ) (hzi : 0 < zi) (hzj : 0 < zj) (st : Bool)
    (H : st = true → (Kf : ℝ) * (D * mj + 1) * (zi / zj) + zi * W < (Kf : ℝ) * (D * mi + (D - 1)))
    (H' : st = false → (Kf : ℝ) * (D * mj + 1) * (zi / zj) + zi * W ≤ (Kf : ℝ) * (D * mi + (D - 1))) :
    Rel st (((mj : ℝ) + 1 / (D : ℝ)) / zj + W / ((D : ℝ) * Kf)) (((mi : ℝ) + 1 - 1 / (D : ℝ)) / zi) := by
  have hD' : (0 : ℝ) < D := by exact_mod_cast (by omega : 0 < D)
  have hK' : (0 : ℝ) < Kf := by exact_mod_cast hK
  have hc : 0 < (D : ℝ) * Kf * zi := by positivity
  have e1 : (((mj : ℝ) + 1 / (D : ℝ)) / zj + W / ((D : ℝ) * Kf)) * ((D : ℝ) * Kf * zi)
      = (Kf : ℝ) * (D * mj + 1) * (zi / zj) + zi * W := by
    field_simp
  have e2 : (((mi : ℝ) + 1 - 1 / (D : ℝ)) / zi) * ((D : ℝ) * Kf * zi) = (Kf : ℝ) * (D * mi + (D - 1)) := by
    field_simp; ring
  cases st
  · simp only [Delta5.N7K4.Rel]
    simp only [Bool.false_eq_true, if_false]
    have := H' rfl
    rw [← e1, ← e2] at this
    exact le_of_mul_le_mul_right this hc
  · simp only [Delta5.N7K4.Rel]
    simp only [if_true]
    have := H rfl
    rw [← e1, ← e2] at this
    exact lt_of_mul_lt_mul_right this hc.le

theorem rel_cap (D Kf : ℕ) (hD : 3 ≤ D) (hK : 0 < Kf) (za Wc : ℝ) (hza : 0 < za) (st : Bool)
    (H : st = true → za * Wc < ((D : ℝ) - 2) * Kf)
    (H' : st = false → za * Wc ≤ ((D : ℝ) - 2) * Kf) :
    Rel st (Wc / ((D : ℝ) * Kf)) ((1 - 2 * (1 / (D : ℝ))) / za) := by
  have hD' : (0 : ℝ) < D := by exact_mod_cast (by omega : 0 < D)
  have hK' : (0 : ℝ) < Kf := by exact_mod_cast hK
  have hc : 0 < (D : ℝ) * Kf * za := by positivity
  have e1 : (Wc / ((D : ℝ) * Kf)) * ((D : ℝ) * Kf * za) = za * Wc := by
    field_simp
  have e2 : ((1 - 2 * (1 / (D : ℝ))) / za) * ((D : ℝ) * Kf * za) = ((D : ℝ) - 2) * Kf := by
    field_simp
  cases st
  · simp only [Delta5.N7K4.Rel]
    simp only [Bool.false_eq_true, if_false]
    have := H' rfl
    rw [← e1, ← e2] at this
    exact le_of_mul_le_mul_right this hc
  · simp only [Delta5.N7K4.Rel]
    simp only [if_true]
    have := H rfl
    rw [← e1, ← e2] at this
    exact lt_of_mul_lt_mul_right this hc.le

end Delta5.Packed
