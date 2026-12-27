import Mathlib
import LRSpectrumFull.Delta5.N7.WLeafQ2D

/-!
# N7.WLeafQ2E: lane value bounds (LEAN_WLEAFQ2, 2026-12-26)
-/

namespace Delta5.N7acc.Q
open Delta5.N7acc

/-- numeric facts: with `a = 2^(W-6)`: `2^W = 64 a`, `2^(W-1) = 32 a`, `2^(W-2) = 16 a`, and small powers are `≤ a` -/
lemma pow_facts (W k : ℕ) (hk : k + 7 ≤ W) :
    (2 : ℕ) ^ W = 64 * 2 ^ (W - 6) ∧ (2 : ℕ) ^ (W - 1) = 32 * 2 ^ (W - 6) ∧ (2 : ℕ) ^ (W - 2) = 16 * 2 ^ (W - 6)
      ∧ (2 : ℕ) ^ k ≤ 2 ^ (W - 6) := by
  refine ⟨?_, ?_, ?_, Nat.pow_le_pow_right (by norm_num) (by omega)⟩
  · rw [show W = (W - 6) + 6 by omega, pow_add]; simp; ring
  · rw [show W - 1 = (W - 6) + 5 by omega, pow_add]; ring
  · rw [show W - 2 = (W - 6) + 4 by omega, pow_add]; ring

/-- integer lane bounds: `0 ≤ u < 2^W` -/
lemma u_bounds (a x1 x2 x3 x4 nl sg : ℕ) (ha : 0 < a) (hsg : sg ≤ 16 * a) (hx1 : x1 ≤ a) (hx2 : x2 ≤ a) (hx3 : x3 ≤ a) (hx4 : x4 ≤ a)
    (hnl : nl ≤ a) (z : ℕ) (hz : z = 0 ∨ z = sg) :
    0 ≤ (x1 : ℤ) + ((x2 : ℤ) + 32 * a - x3) + nl - x4 - z ∧ (x1 : ℤ) + ((x2 : ℤ) + 32 * a - x3) + nl - x4 - z < 64 * a := by
  rcases hz with rfl | rfl <;> constructor <;> omega

end Delta5.N7acc.Q
