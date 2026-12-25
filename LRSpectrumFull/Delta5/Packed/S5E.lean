import Mathlib
import LRSpectrumFull.Delta5.Packed.S5D

/-!
# Packed.S5E: `thrv` as a lane function
-/

namespace Delta5.Packed

theorem pow7_lt (a : ℕ) (ha : a < 8) : 2 ^ a < BB := by
  exact lt_of_le_of_lt (Nat.pow_le_pow_right (by norm_num) (by omega) : 2 ^ a ≤ 2 ^ 7) (by decide +kernel)

theorem thr_lane2_lt {D Kf a : ℕ} (hD : D < 256) (hK : Kf < 256) (ha : a < 8) :
    2 ^ a * ((D - 2) * Kf * 2 ^ 40) < BB := by
  have h1 : 2 ^ a * ((D - 2) * Kf * 2 ^ 40) ≤ 2 ^ 7 * (255 * 255 * 2 ^ 40) :=
    Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) (by omega))
      (Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) le_rfl)
  exact lt_of_le_of_lt h1 (by decide +kernel)

theorem thrv_P2 (D Kf e s g : ℕ) (hD : D < 256) (hK : Kf < 256) (he : e ≤ 1) (hsg : s + g ≤ 7) :
    Nat.add (Nat.shiftRight (Nat.mul (Nat.mul (Nat.mul (Nat.sub D 2) Kf) ONEK)
        (Nat.land POW2V (lanesR (Nat.mul 8 (Nat.add s 1)) (Nat.add (Nat.mul 8 (Nat.add s g)) 1)))) s)
      (Nat.mul e (Nat.land ONES8 (lanesR (Nat.mul 8 (Nat.add s 1)) (Nat.add (Nat.mul 8 (Nat.add s g)) 1))))
    = pk (fun l => if l % 8 = 0 ∧ s < l / 8 ∧ l / 8 ≤ s + g then (D - 2) * Kf * 2 ^ 40 * 2 ^ (l / 8 - s) + e else 0) 64 := by
  have hL : lanesR (Nat.mul 8 (Nat.add s 1)) (Nat.add (Nat.mul 8 (Nat.add s g)) 1)
      = pk (fun l => if 8 * (s + 1) ≤ l ∧ l < 8 * (s + g) + 1 then BM else 0) 64 :=
    lanesR_pk' (8 * (s + 1)) (8 * (s + g) + 1) 64 (by omega)
  have hPow : Nat.land POW2V (lanesR (Nat.mul 8 (Nat.add s 1)) (Nat.add (Nat.mul 8 (Nat.add s g)) 1))
      = pk (fun l => if 8 * (s + 1) ≤ l ∧ l < 8 * (s + g) + 1 then (if l % 8 = 0 then 2 ^ (l / 8) else 0) else 0) 64 := by
    have hb : ∀ l, l < 64 → (if l % 8 = 0 then 2 ^ (l / 8) else 0) < BB := by
      intro l hl; split_ifs
      · exact pow7_lt _ (by omega)
      · exact BB_pos
    rw [hL, POW2V_pk, pk_land (fun l hl => hb l hl) (fun l _ => bm_lt _)]
    apply pk_congr; intro l hl
    rw [land_mask _ (hb l hl)]
  have hMul : Nat.mul (Nat.mul (Nat.mul (Nat.sub D 2) Kf) ONEK)
        (Nat.land POW2V (lanesR (Nat.mul 8 (Nat.add s 1)) (Nat.add (Nat.mul 8 (Nat.add s g)) 1)))
      = pk (fun l => (if 8 * (s + 1) ≤ l ∧ l < 8 * (s + g) + 1 then (if l % 8 = 0 then 2 ^ (l / 8) else 0) else 0)
          * ((D - 2) * Kf * 2 ^ 40)) 64 := by
    rw [hPow, ONEK_eq]
    exact (Nat.mul_comm _ _).trans (pk_mul _ ((D - 2) * Kf * 2 ^ 40) 64)
  have hShr : Nat.shiftRight (Nat.mul (Nat.mul (Nat.mul (Nat.sub D 2) Kf) ONEK)
        (Nat.land POW2V (lanesR (Nat.mul 8 (Nat.add s 1)) (Nat.add (Nat.mul 8 (Nat.add s g)) 1)))) s
      = pk (fun l => (if 8 * (s + 1) ≤ l ∧ l < 8 * (s + g) + 1 then (if l % 8 = 0 then 2 ^ (l / 8) else 0) else 0)
          * ((D - 2) * Kf * 2 ^ 40) / 2 ^ s) 64 := by
    rw [hMul]
    apply shr_pk
    intro l hl
    by_cases h1 : 8 * (s + 1) ≤ l ∧ l < 8 * (s + g) + 1
    · rw [if_pos h1]
      by_cases h2 : l % 8 = 0
      · rw [if_pos h2]
        exact Dvd.dvd.mul_right (pow_dvd_pow 2 (by omega)) _
      · rw [if_neg h2]; simp
    · rw [if_neg h1]; simp
  have hOnes : Nat.mul e (Nat.land ONES8 (lanesR (Nat.mul 8 (Nat.add s 1)) (Nat.add (Nat.mul 8 (Nat.add s g)) 1)))
      = pk (fun l => (if 8 * (s + 1) ≤ l ∧ l < 8 * (s + g) + 1 then (if l % 8 = 0 then 1 else 0) else 0) * e) 64 := by
    rw [hL, ONES8_pk]
    have hb : ∀ l, l < 64 → (if l % 8 = 0 then 1 else 0) < BB := by
      intro l _; split_ifs
      · decide +kernel
      · exact BB_pos
    rw [pk_land (fun l hl => hb l hl) (fun l _ => bm_lt _)]
    have : pk (fun l => Nat.land (if l % 8 = 0 then 1 else 0) (if 8 * (s + 1) ≤ l ∧ l < 8 * (s + g) + 1 then BM else 0)) 64
        = pk (fun l => if 8 * (s + 1) ≤ l ∧ l < 8 * (s + g) + 1 then (if l % 8 = 0 then 1 else 0) else 0) 64 := by
      apply pk_congr; intro l hl; rw [land_mask _ (hb l hl)]
    rw [this]
    exact (Nat.mul_comm _ _).trans (pk_mul _ e 64)
  rw [hShr, hOnes]
  show pk _ 64 + pk _ 64 = _
  rw [pk_add]
  apply pk_congr; intro l hl
  beta_reduce
  by_cases h1 : l % 8 = 0 ∧ s < l / 8 ∧ l / 8 ≤ s + g
  · have h2 : 8 * (s + 1) ≤ l ∧ l < 8 * (s + g) + 1 := by omega
    rw [if_pos h1, if_pos h2, if_pos h2]
    simp only [if_pos h1.1]
    have e1 : 2 ^ (l / 8) * ((D - 2) * Kf * 2 ^ 40) / 2 ^ s = (D - 2) * Kf * 2 ^ 40 * 2 ^ (l / 8 - s) := by
      have : 2 ^ (l / 8) = 2 ^ s * 2 ^ (l / 8 - s) := by rw [← pow_add, Nat.add_sub_cancel' (by omega : s ≤ l / 8)]
      rw [this]
      have hQ : 0 < 2 ^ s := by positivity
      generalize (D - 2) * Kf * 2 ^ 40 = A
      generalize 2 ^ (l / 8 - s) = P
      generalize 2 ^ s = Q at hQ ⊢
      rw [Nat.mul_assoc, Nat.mul_div_cancel_left _ hQ, Nat.mul_comm]
    rw [e1]; ring
  · have h2 : ¬ (8 * (s + 1) ≤ l ∧ l < 8 * (s + g) + 1) ∨ l % 8 ≠ 0 := by omega
    rw [if_neg h1]
    rcases h2 with h2 | h2
    · rw [if_neg h2, if_neg h2]; simp
    · by_cases h3 : 8 * (s + 1) ≤ l ∧ l < 8 * (s + g) + 1
      · rw [if_pos h3, if_pos h3, if_neg h2, if_neg h2]; simp
      · rw [if_neg h3, if_neg h3]; simp

theorem thrv_pk (D Kf e s g t : ℕ) (hD : D < 256) (hD2 : 2 ≤ D) (hK : Kf < 256) (he : e ≤ 1) (hsg : s + g ≤ 7) :
    thrv D Kf e s g (msv t s) = pk (thrL D Kf e s g t) 64 := by
  have h1 := thrv_P1 D Kf e s g t hD hK he (by omega)
  have h2 := thrv_P2 D Kf e s g hD hK he hsg
  unfold thrv
  rw [h1, h2, show Nat.add (pk _ 64) (pk _ 64) = _ from pk_add _ _ _]
  apply pk_congr; intro l hl
  unfold thrL
  beta_reduce
  by_cases c0 : l % 8 = 0
  · by_cases c1 : l / 8 ≤ s
    · have : ¬ (s < l / 8) := by omega
      simp [c0, c1, this]
    · by_cases c2 : l / 8 ≤ s + g
      · simp [c0, c1, c2, show s < l / 8 by omega]
      · simp [c0, c1, c2]
  · simp [c0]

end Delta5.Packed
