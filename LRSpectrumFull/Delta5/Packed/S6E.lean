import Mathlib
import LRSpectrumFull.Delta5.Packed.S6D
import LRSpectrumFull.Delta5.Packed.S5K

/-!
# Packed.S6E: the row inequalities of a passing leaf, as real inequalities
-/

namespace Delta5.Packed
open Delta5.N7K4 (lgetN Wl wsR Rel)

theorem thrL_row (D Kf e s g t i : ℕ) (hi : i ≤ s) :
    thrL D Kf e s g t (8 * i) = Kf * D * 2 ^ 40 * mOf t i + (Kf * (D - 1) * 2 ^ 40 + e) := by
  unfold thrL
  have e1 : 8 * i % 8 = 0 := Nat.mul_mod_right 8 i
  have e2 : 8 * i / 8 = i := Nat.mul_div_cancel_left i (by norm_num)
  rw [if_pos e1, e2, if_pos hi]

theorem thrL_cap (D Kf e s g t a : ℕ) (ha1 : s < a) (ha2 : a ≤ s + g) :
    thrL D Kf e s g t (8 * a) = (D - 2) * Kf * 2 ^ 40 * 2 ^ (a - s) + e := by
  unfold thrL
  have e1 : 8 * a % 8 = 0 := Nat.mul_mod_right 8 a
  have e2 : 8 * a / 8 = a := Nat.mul_div_cancel_left a (by norm_num)
  rw [if_pos e1, e2, if_neg (by omega), if_pos ha2]

/-- the shared real core of a row inequality -/
theorem row_core (c T0 e a b S V : ℕ) (zi zj W : ℝ) (hzi : 0 < zi) (hzj : 0 < zj) (hW : 0 ≤ W)
    (hc : 0 < c) (he : e ≤ 1)
    (hSW : (2 : ℝ) ^ 40 * zi * W ≤ (S : ℝ))
    (hcase : (c * V + S < T0 * 2 ^ 40 + e ∧ (2 : ℝ) ^ 40 * (zi / zj) ≤ V) ∨
             (0 < a ∧ zi * (b : ℝ) ≤ (a : ℝ) * zj ∧ c * a * 2 ^ 40 + (S + e) * b < (T0 * 2 ^ 40 + e) * b + e)) :
    (e = 0 → (c : ℝ) * (zi / zj) + zi * W < (T0 : ℝ)) ∧ (e = 1 → (c : ℝ) * (zi / zj) + zi * W ≤ (T0 : ℝ)) := by
  have h240 : (0 : ℝ) < 2 ^ 40 := by positivity
  have hq : 0 ≤ zi / zj := by positivity
  -- the key inequality  2^40 (c q + zi W) ≤ T0 2^40 + (e - 1 or ...)
  have key : (e = 0 → (2 : ℝ) ^ 40 * ((c : ℝ) * (zi / zj) + zi * W) < (T0 : ℝ) * 2 ^ 40) ∧
             (e = 1 → (2 : ℝ) ^ 40 * ((c : ℝ) * (zi / zj) + zi * W) ≤ (T0 : ℝ) * 2 ^ 40) := by
    rcases hcase with ⟨hl, hv⟩ | ⟨ha, hz, hn⟩
    · have hA : (2 : ℝ) ^ 40 * ((c : ℝ) * (zi / zj) + zi * W) ≤ ((c * V + S : ℕ) : ℝ) := by
        push_cast
        have : (c : ℝ) * ((2 : ℝ) ^ 40 * (zi / zj)) ≤ (c : ℝ) * V := mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg _)
        nlinarith
      constructor
      · intro h0
        subst h0
        have : ((c * V + S : ℕ) : ℝ) < (T0 : ℝ) * 2 ^ 40 := by exact_mod_cast (by simpa using hl)
        linarith
      · intro h1
        subst h1
        have : c * V + S ≤ T0 * 2 ^ 40 := by omega
        have : ((c * V + S : ℕ) : ℝ) ≤ (T0 : ℝ) * 2 ^ 40 := by exact_mod_cast this
        linarith
    · have hb : 0 < b := by
        by_contra hb0
        have hb0' : b = 0 := by omega
        subst hb0'
        have : c * a * 2 ^ 40 < e := by simpa using hn
        have h1 : 1 ≤ c * a * 2 ^ 40 := by
          have : 1 ≤ c * a := Nat.mul_pos hc ha
          calc 1 ≤ c * a := this
            _ ≤ c * a * 2 ^ 40 := Nat.le_mul_of_pos_right _ (by positivity)
        omega
      have hbR : (0 : ℝ) < b := by exact_mod_cast hb
      have hqb : zi / zj ≤ (a : ℝ) / b := by
        rw [div_le_div_iff₀ hzj hbR]; linarith
      -- c a 2^40 + S b < T0 2^40 b + e   (nat), cast
      have hn2 : c * a * 2 ^ 40 + S * b < T0 * 2 ^ 40 * b + e := by nlinarith
      have hdiv : (2 : ℝ) ^ 40 * ((c : ℝ) * (zi / zj) + zi * W) ≤ (c : ℝ) * ((a : ℝ) / b) * 2 ^ 40 + (S : ℝ) := by
        have h1 : (c : ℝ) * (zi / zj) ≤ (c : ℝ) * ((a : ℝ) / b) := mul_le_mul_of_nonneg_left hqb (Nat.cast_nonneg _)
        nlinarith
      have hdv : ((c : ℝ) * ((a : ℝ) / b) * 2 ^ 40 + (S : ℝ)) * b = (c : ℝ) * a * 2 ^ 40 + (S : ℝ) * b := by
        field_simp
      constructor
      · intro h0
        subst h0
        have h3 : ((c * a * 2 ^ 40 + S * b : ℕ) : ℝ) < ((T0 * 2 ^ 40 * b : ℕ) : ℝ) := by
          exact_mod_cast (by simpa using hn2)
        push_cast at h3
        have : ((c : ℝ) * ((a : ℝ) / b) * 2 ^ 40 + (S : ℝ)) * b < (T0 : ℝ) * 2 ^ 40 * b := by rw [hdv]; linarith
        have := lt_of_mul_lt_mul_right this hbR.le
        linarith
      · intro h1
        subst h1
        have h4 : c * a * 2 ^ 40 + S * b ≤ T0 * 2 ^ 40 * b := by omega
        have h3 : ((c * a * 2 ^ 40 + S * b : ℕ) : ℝ) ≤ ((T0 * 2 ^ 40 * b : ℕ) : ℝ) := by exact_mod_cast h4
        push_cast at h3
        have : ((c : ℝ) * ((a : ℝ) / b) * 2 ^ 40 + (S : ℝ)) * b ≤ (T0 : ℝ) * 2 ^ 40 * b := by rw [hdv]; linarith
        have := le_of_mul_le_mul_right this hbR
        linarith
  refine ⟨fun h0 => ?_, fun h1 => ?_⟩
  · have := key.1 h0
    nlinarith
  · have := key.2 h1
    nlinarith

end Delta5.Packed
