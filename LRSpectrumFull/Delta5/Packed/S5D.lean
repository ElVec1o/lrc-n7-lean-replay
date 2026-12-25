import Mathlib
import LRSpectrumFull.Delta5.Packed.S5C

/-!
# Packed.S5D: the thresholds `thrv` as a lane function
-/

namespace Delta5.Packed

theorem fld_lt (t o w : ℕ) : fld t o w < 2 ^ w := by
  unfold fld
  rw [show Nat.sub (Nat.shiftLeft 1 w) 1 = 2 ^ w - 1 by rw [shl1]; rfl, show Nat.land (Nat.shiftRight t o) (2 ^ w - 1) = (t >>> o) &&& (2 ^ w - 1) from rfl,
    Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_lt _ (by positivity)

theorem mOf_lt (t i : ℕ) : mOf t i < 2 ^ 32 := fld_lt _ _ _

theorem ONEK_eq : ONEK = 2 ^ 40 := by decide +kernel

theorem msv_pk (t : ℕ) : ∀ s, s ≤ 7 →
    msv t s = pk (fun l => if l % 8 = 0 ∧ l / 8 ≤ s then mOf t (l / 8) else 0) 64
  | 0, _ => by
      show Nat.shiftLeft (mOf t 0) 0 = _
      rw [shl_def, Nat.shiftLeft_zero]
      have := single_lane (mOf t 0) 0 (by norm_num)
      rw [pow_zero, mul_one] at this
      rw [this]; apply pk_congr; intro l _
      by_cases h : l = 0
      · subst h; simp
      · rw [if_neg h, if_neg]; omega
  | n + 1, hs => by
      show Nat.add (Nat.shiftLeft (mOf t (n + 1)) (Nat.mul 1024 (n + 1))) (msv t n) = _
      rw [msv_pk t n (by omega), shl_def, Nat.shiftLeft_eq]
      have e1 : (2 : ℕ) ^ Nat.mul 1024 (n + 1) = BB ^ (8 * (n + 1)) := by
        rw [BBpow_eq]; show 2 ^ (1024 * (n + 1)) = 2 ^ (128 * (8 * (n + 1))); congr 1; ring
      rw [e1, single_lane _ _ (by omega)]
      show pk _ 64 + pk _ 64 = _
      rw [pk_add]; apply pk_congr; intro l _
      by_cases h : l = 8 * (n + 1)
      · subst h
        have hh : 8 * (n + 1) % 8 = 0 ∧ 8 * (n + 1) / 8 ≤ n + 1 := ⟨by omega, by omega⟩
        have hn : ¬ (8 * (n + 1) % 8 = 0 ∧ 8 * (n + 1) / 8 ≤ n) := by omega
        have hd : 8 * (n + 1) / 8 = n + 1 := by omega
        simp only [if_true, if_pos hh, if_neg hn, hd]
        simp
      · rw [if_neg h]
        by_cases h2 : l % 8 = 0 ∧ l / 8 ≤ n + 1
        · have h3 : l % 8 = 0 ∧ l / 8 ≤ n := ⟨h2.1, by omega⟩
          rw [if_pos h2, if_pos h3]; simp
        · have h3 : ¬ (l % 8 = 0 ∧ l / 8 ≤ n) := by omega
          rw [if_neg h2, if_neg h3]

theorem lanesR_pk' (lo hi N : ℕ) (hN : hi ≤ N) :
    lanesR lo hi = pk (fun l => if lo ≤ l ∧ l < hi then BM else 0) N := by
  by_cases h : lo ≤ hi
  · exact lanesR_pk lo hi N h hN
  · rw [lanesR_eq, Nat.sub_eq_zero_of_le (Nat.pow_le_pow_right (by norm_num) (by omega))]
    rw [pk_congr N (g := fun _ => 0) (fun l _ => by rw [if_neg (by omega)])]
    exact (pk_zero N).symm

def thrL (D Kf e s g t l : ℕ) : ℕ :=
  if l % 8 = 0 then
    (if l / 8 ≤ s then Kf * D * 2 ^ 40 * mOf t (l / 8) + (Kf * (D - 1) * 2 ^ 40 + e)
     else if l / 8 ≤ s + g then (D - 2) * Kf * 2 ^ 40 * 2 ^ (l / 8 - s) + e else 0)
  else 0

theorem thr_lane1_lt {D Kf e m : ℕ} (hD : D < 256) (hK : Kf < 256) (he : e ≤ 1) (hm : m < 2 ^ 32) :
    Kf * D * 2 ^ 40 * m + (Kf * (D - 1) * 2 ^ 40 + e) < BB := by
  have h1 : Kf * D * 2 ^ 40 * m ≤ 255 * 255 * 2 ^ 40 * 2 ^ 32 :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) le_rfl) hm.le
  have h2 : Kf * (D - 1) * 2 ^ 40 ≤ 255 * 255 * 2 ^ 40 :=
    Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) le_rfl
  have h3 : 255 * 255 * 2 ^ 40 * 2 ^ 32 + (255 * 255 * 2 ^ 40 + 1) < BB := by decide +kernel
  exact lt_of_le_of_lt (Nat.add_le_add h1 (Nat.add_le_add h2 he)) h3

theorem thrv_P1 (D Kf e s g t : ℕ) (hD : D < 256) (hK : Kf < 256) (he : e ≤ 1) (hs : s ≤ 7) :
    Nat.land (Nat.add (Nat.mul (Nat.mul (Nat.mul Kf D) ONEK) (msv t s))
        (Nat.mul (Nat.add (Nat.mul (Nat.mul Kf (Nat.sub D 1)) ONEK) e) ONES8)) (lanesR 0 (Nat.add (Nat.mul 8 s) 1))
      = pk (fun l => if l % 8 = 0 ∧ l / 8 ≤ s then Kf * D * 2 ^ 40 * mOf t (l / 8) + (Kf * (D - 1) * 2 ^ 40 + e) else 0) 64 := by
  have hA : Nat.mul (Nat.mul (Nat.mul Kf D) ONEK) (msv t s) =
      pk (fun l => (if l % 8 = 0 ∧ l / 8 ≤ s then mOf t (l / 8) else 0) * (Kf * D * 2 ^ 40)) 64 := by
    rw [msv_pk t s hs, ONEK_eq]
    exact (Nat.mul_comm _ _).trans (pk_mul (fun l => if l % 8 = 0 ∧ l / 8 ≤ s then mOf t (l / 8) else 0) (Kf * D * 2 ^ 40) 64)
  have hB : Nat.mul (Nat.add (Nat.mul (Nat.mul Kf (Nat.sub D 1)) ONEK) e) ONES8 =
      pk (fun l => (if l % 8 = 0 then 1 else 0) * (Kf * (D - 1) * 2 ^ 40 + e)) 64 := by
    rw [ONES8_pk, ONEK_eq]
    exact (Nat.mul_comm _ _).trans (pk_mul (fun l => if l % 8 = 0 then 1 else 0) (Kf * (D - 1) * 2 ^ 40 + e) 64)
  have hsum : Nat.add (Nat.mul (Nat.mul (Nat.mul Kf D) ONEK) (msv t s))
        (Nat.mul (Nat.add (Nat.mul (Nat.mul Kf (Nat.sub D 1)) ONEK) e) ONES8)
      = pk (fun l => (if l % 8 = 0 ∧ l / 8 ≤ s then mOf t (l / 8) else 0) * (Kf * D * 2 ^ 40)
          + (if l % 8 = 0 then 1 else 0) * (Kf * (D - 1) * 2 ^ 40 + e)) 64 := by
    rw [hA, hB]; exact pk_add _ _ _
  have hb : ∀ l, l < 64 → (if l % 8 = 0 ∧ l / 8 ≤ s then mOf t (l / 8) else 0) * (Kf * D * 2 ^ 40)
          + (if l % 8 = 0 then 1 else 0) * (Kf * (D - 1) * 2 ^ 40 + e) < BB := by
    intro l _
    by_cases h1 : l % 8 = 0 ∧ l / 8 ≤ s
    · rw [if_pos h1, if_pos h1.1]
      have := thr_lane1_lt (m := mOf t (l / 8)) hD hK he (mOf_lt t _)
      calc _ = Kf * D * 2 ^ 40 * mOf t (l / 8) + (Kf * (D - 1) * 2 ^ 40 + e) := by ring
        _ < BB := this
    · rw [if_neg h1]
      by_cases h2 : l % 8 = 0
      · rw [if_pos h2]
        have h3 : Kf * (D - 1) * 2 ^ 40 + e ≤ 255 * 255 * 2 ^ 40 + 1 :=
          Nat.add_le_add (Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) le_rfl) he
        have h4 : 255 * 255 * 2 ^ 40 + 1 < BB := by decide +kernel
        simpa using lt_of_le_of_lt h3 h4
      · rw [if_neg h2]; simp
  have hL : lanesR 0 (Nat.add (Nat.mul 8 s) 1) = pk (fun l => if 0 ≤ l ∧ l < 8 * s + 1 then BM else 0) 64 :=
    lanesR_pk' 0 (8 * s + 1) 64 (by omega)
  rw [hsum, hL]
  rw [pk_land (fun l hl => hb l hl) (fun l _ => bm_lt _)]
  apply pk_congr; intro l hl
  rw [land_mask _ (hb l hl)]
  by_cases h1 : l % 8 = 0 ∧ l / 8 ≤ s
  · have h2 : 0 ≤ l ∧ l < 8 * s + 1 := ⟨by omega, by omega⟩
    rw [if_pos h2, if_pos h1, if_pos h1, if_pos h1.1]; ring
  · by_cases h2 : l % 8 = 0
    · have h3 : ¬ (0 ≤ l ∧ l < 8 * s + 1) := by omega
      rw [if_neg h3, if_neg h1]
    · rw [if_neg h1]
      by_cases h3 : 0 ≤ l ∧ l < 8 * s + 1
      · rw [if_pos h3, if_neg h1, if_neg h2]; simp
      · rw [if_neg h3, if_neg h1]

end Delta5.Packed
