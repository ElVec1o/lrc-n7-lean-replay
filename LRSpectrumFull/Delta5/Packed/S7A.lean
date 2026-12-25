import Mathlib
import LRSpectrumFull.Delta5.Packed.S6H

/-!
# Packed.S7A: the exact matrix `X` primitives agree with the old digit format
-/

namespace Delta5.Packed
open Delta5.N7K4 (Valid dig setd mkE TT T okE)

theorem TT_eq' : Delta5.N7K4.TT = 2 ^ 256 := by decide +kernel
theorem T_eq' : Delta5.N7K4.T = 2 ^ 128 := by decide +kernel

theorem mkx_eq (p q : ℕ) : mkx p q = mkE p q := by
  unfold mkx Delta5.N7K4.mkE
  have h : T128 = Delta5.N7K4.T := by decide +kernel
  rw [h]
  cases hc : (Nat.blt p Delta5.N7K4.T && Nat.blt q Delta5.N7K4.T)
  · simp only [cond_false]
  · simp only [cond_true]
    show p <<< 128 + q = p * Delta5.N7K4.T + q
    rw [Nat.shiftLeft_eq, T_eq']

theorem xset_eq (X k v : ℕ) : xset X k v = setd X k v := by
  unfold xset Delta5.N7K4.setd
  rw [xent_dig]
  show X - (dig X k <<< (256 * k)) + (v <<< (256 * k)) = X - dig X k * Delta5.N7K4.TT ^ k + v * Delta5.N7K4.TT ^ k
  rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, TT_eq', ← pow_mul]

theorem valid_xset {X : ℕ} {z : ℕ → ℝ} (hV : Valid X z) (k v : ℕ) (hv : v < TT)
    (hok : k < 64 → okE z (k / 8) (k % 8) v) : Valid (xset X k v) z := by
  rw [xset_eq]; exact Delta5.N7K4.valid_setd hV k v hv hok

end Delta5.Packed
