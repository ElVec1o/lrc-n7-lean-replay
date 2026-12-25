import Mathlib
import LRSpectrumFull.Delta5.N7K4.Pack
import LRSpectrumFull.Delta5.Packed.S5G

/-!
# Packed.S5H: exact-path soundness (`pathG`) and the fix tokens
-/

namespace Delta5.Packed
open Delta5.N7K4 (Valid okE eP eQ dig)

theorem xent_dig (X k : ℕ) : xent X k = dig X k := by
  unfold xent dig
  show (X >>> (256 * k)) &&& TT256M = X / Delta5.N7K4.TT ^ k % Delta5.N7K4.TT
  rw [Nat.shiftRight_eq_div_pow, show TT256M = 2 ^ 256 - 1 by decide +kernel, Nat.and_two_pow_sub_one_eq_mod,
    show Delta5.N7K4.TT = 2 ^ 256 by decide +kernel, ← pow_mul]

theorem xp_eP (e : ℕ) : xp e = eP e := by
  unfold xp eP
  show e >>> 128 = e / Delta5.N7K4.T
  rw [Nat.shiftRight_eq_div_pow, show Delta5.N7K4.T = 2 ^ 128 by decide +kernel]

theorem xq_eQ (e : ℕ) : xq e = eQ e := by
  unfold xq eQ
  show e &&& T128M = e % Delta5.N7K4.T
  rw [show T128M = 2 ^ 128 - 1 by decide +kernel, Nat.and_two_pow_sub_one_eq_mod,
    show Delta5.N7K4.T = 2 ^ 128 by decide +kernel]

theorem pathG_sound (X : ℕ) (z : ℕ → ℝ) (hV : Valid X z) (hpos : ∀ k, k ≤ 7 → 0 < z k) (j : ℕ) (hj : j < 8) :
    ∀ (L cur ks P Q P' Q' : ℕ), cur < 8 → pathG X j L cur ks P Q = some (P', Q') →
      ∃ a b : ℕ, 0 < a ∧ P' = P * a ∧ Q' = Q * b ∧ z cur * (b : ℝ) ≤ (a : ℝ) * z j := by
  intro L
  induction L with
  | zero =>
    intro cur ks P Q P' Q' hc h
    unfold pathG at h
    have hok := Delta5.N7K4.ent_ok hV hc hj
    unfold Delta5.N7K4.ent at hok
    rw [← xent_dig] at hok
    by_cases h0 : Nat.beq (xp (xent X (8 * cur + j))) 0 = true
    · simp only [Nat.add_eq, Nat.mul_eq] at h
      rw [h0] at h; simp at h
    · simp only [Nat.add_eq, Nat.mul_eq] at h
      have h0' : Nat.beq (xp (xent X (8 * cur + j))) 0 = false := Bool.eq_false_iff.2 h0
      have hne : xp (xent X (8 * cur + j)) ≠ 0 := fun e => h0 (by rw [e]; rfl)
      rw [h0'] at h
      simp only [cond_false, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨hP, hQ⟩ := h
      refine ⟨xp (xent X (8 * cur + j)), xq (xent X (8 * cur + j)), Nat.pos_of_ne_zero hne, hP.symm, hQ.symm, ?_⟩
      rw [xp_eP, xq_eQ]
      rcases hok with hz | hz
      · exact absurd (by rw [xp_eP]; exact hz) hne
      · exact hz
  | succ L ih =>
    intro cur ks P Q P' Q' hc h
    unfold pathG at h
    simp only [Nat.add_eq, Nat.mul_eq] at h
    have hk : Nat.land ks 7 < 8 := by
      rw [land_def]; exact lt_of_le_of_lt Nat.and_le_right (by norm_num)
    have hok := Delta5.N7K4.ent_ok hV hc hk
    unfold Delta5.N7K4.ent at hok
    rw [← xent_dig] at hok
    by_cases h0 : Nat.beq (xp (xent X (8 * cur + Nat.land ks 7))) 0 = true
    · rw [h0] at h; simp at h
    · have h0' : Nat.beq (xp (xent X (8 * cur + Nat.land ks 7))) 0 = false := Bool.eq_false_iff.2 h0
      have hne : xp (xent X (8 * cur + Nat.land ks 7)) ≠ 0 := fun e => h0 (by rw [e]; rfl)
      rw [h0'] at h
      simp only [cond_false] at h
      obtain ⟨a1, b1, ha1, hP, hQ, hz⟩ := ih (Nat.land ks 7) (Nat.shiftRight ks 4) _ _ P' Q' hk h
      have hstep : z cur * (xq (xent X (8 * cur + Nat.land ks 7)) : ℝ) ≤ (xp (xent X (8 * cur + Nat.land ks 7)) : ℝ) * z (Nat.land ks 7) := by
        rw [xp_eP, xq_eQ]
        rcases hok with hz | hz
        · exact absurd (by rw [xp_eP]; exact hz) hne
        · exact hz
      refine ⟨xp (xent X (8 * cur + Nat.land ks 7)) * a1, xq (xent X (8 * cur + Nat.land ks 7)) * b1, Nat.mul_pos (Nat.pos_of_ne_zero hne) ha1, ?_, ?_, ?_⟩
      · rw [hP]; ring
      · rw [hQ]; ring
      · have hb1 : (0 : ℝ) ≤ b1 := Nat.cast_nonneg _
        have := mul_le_mul_of_nonneg_right hstep hb1
        have h2 : z (Nat.land ks 7) * (b1 : ℝ) ≤ (a1 : ℝ) * z j := hz
        have hp0 : (0 : ℝ) ≤ (xp (xent X (8 * cur + Nat.land ks 7)) : ℝ) := Nat.cast_nonneg _
        have := mul_le_mul_of_nonneg_left h2 hp0
        push_cast
        nlinarith

end Delta5.Packed
