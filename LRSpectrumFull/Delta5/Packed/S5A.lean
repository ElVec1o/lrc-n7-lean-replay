import Mathlib
import LRSpectrumFull.Delta5.Packed.S4Valid
import LRSpectrumFull.Delta5.Packed.Core2

/-!
# Packed.S5A: masks of consecutive lanes, single lanes, right shifts of lane vectors
-/

namespace Delta5.Packed

theorem shl1 (n : ℕ) : Nat.shiftLeft 1 n = 2 ^ n := by rw [shl_def, Nat.shiftLeft_eq, one_mul]

theorem lanesR_eq (lo hi : ℕ) : lanesR lo hi = 2 ^ (128 * hi) - 2 ^ (128 * lo) := by
  unfold lanesR
  show Nat.shiftLeft 1 (128 * hi) - Nat.shiftLeft 1 (128 * lo) = _
  rw [shl1, shl1]

theorem lanesR_pk_aux (lo : ℕ) : ∀ k, lanesR lo (lo + k) = pk (fun l => if lo ≤ l ∧ l < lo + k then BM else 0) (lo + k)
  | 0 => by
      rw [lanesR_eq, add_zero, Nat.sub_self]
      rw [pk_congr lo (g := fun _ => 0) (fun l hl => by simp [show ¬ lo ≤ l by omega])]
      exact (pk_zero lo).symm
  | k + 1 => by
      have ih := lanesR_pk_aux lo k
      rw [show lo + (k + 1) = (lo + k) + 1 by omega, pk]
      have e1 : lanesR lo (lo + k + 1) = lanesR lo (lo + k) + BM * BB ^ (lo + k) := by
        rw [lanesR_eq, lanesR_eq]
        have hle : 2 ^ (128 * lo) ≤ 2 ^ (128 * (lo + k)) := Nat.pow_le_pow_right (by norm_num) (by omega)
        have e2 : 2 ^ (128 * (lo + k + 1)) = BB * 2 ^ (128 * (lo + k)) := by
          rw [show 128 * (lo + k + 1) = 128 * (lo + k) + 128 by ring, pow_add]; simp only [BB]; ring
        have e3 : BB ^ (lo + k) = 2 ^ (128 * (lo + k)) := BBpow_eq _
        rw [e3, e2, BM_eq]
        generalize 2 ^ (128 * (lo + k)) = b at *
        generalize 2 ^ (128 * lo) = a at *
        simp only [BB]
        omega
      rw [e1, ih]
      congr 1
      · apply pk_congr; intro l hl
        have : l < lo + k := hl
        by_cases h : lo ≤ l
        · rw [if_pos ⟨h, this⟩, if_pos ⟨h, by omega⟩]
        · rw [if_neg (by omega), if_neg (by omega)]
      · rw [if_pos ⟨by omega, by omega⟩]

theorem lanesR_pk (lo hi N : ℕ) (h : lo ≤ hi) (hN : hi ≤ N) :
    lanesR lo hi = pk (fun l => if lo ≤ l ∧ l < hi then BM else 0) N := by
  obtain ⟨k, rfl⟩ : ∃ k, hi = lo + k := ⟨hi - lo, by omega⟩
  rw [lanesR_pk_aux, pk_extend hN (fun l h1 h2 => by rw [if_neg (by omega)])]

/-- a single lane -/
theorem single_lane (x k : ℕ) (hk : k < 64) : x * BB ^ k = pk (fun l => if l = k then x else 0) 64 := by
  rw [pk_extend (n := k + 1) (by omega) (fun l h1 h2 => by rw [if_neg (by omega)]), pk,
    pk_congr k (g := fun _ => 0) (fun l hl => by rw [if_neg (by omega)]), pk_zero]
  simp

/-- right shift of a lane vector whose lanes are divisible by `2^s` -/
theorem shr_pk (f : ℕ → ℕ) (n s : ℕ) (hf : ∀ l, l < n → 2 ^ s ∣ f l) :
    Nat.shiftRight (pk f n) s = pk (fun l => f l / 2 ^ s) n := by
  have e : pk f n = pk (fun l => f l / 2 ^ s) n * 2 ^ s := by
    rw [pk_mul]; apply pk_congr; intro l hl
    exact (Nat.div_mul_cancel (hf l hl)).symm
  rw [e, shr_def, Nat.shiftRight_eq_div_pow, Nat.mul_div_cancel _ (by positivity)]

end Delta5.Packed
