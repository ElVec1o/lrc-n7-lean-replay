import Mathlib
import LRSpectrumFull.Delta5.Packed.S5A

/-!
# Packed.S5B: the weight vector `wrev` and the row sums `sigv` as lane functions
-/

namespace Delta5.Packed

/-- weight of column `b` -/
def wv (s g Kf c b : ℕ) : ℕ :=
  if s < b ∧ b ≤ s + g then Kf * 2 ^ (b - s) else if s + g < b ∧ b ≤ 7 then 2 ^ g * (2 * c) else 0

theorem wv_lt (s g Kf c b : ℕ) (hs : s + g ≤ 7) (hK : Kf < 256) (hc : c < 256) : wv s g Kf c b < 2 ^ 16 := by
  unfold wv
  split_ifs with h1 h2
  · have : b - s ≤ 7 := by omega
    have h3 : 2 ^ (b - s) ≤ 2 ^ 7 := Nat.pow_le_pow_right (by norm_num) this
    calc Kf * 2 ^ (b - s) ≤ 255 * 2 ^ 7 := Nat.mul_le_mul (by omega) h3
      _ < 2 ^ 16 := by norm_num
  · have h3 : 2 ^ g ≤ 2 ^ 7 := Nat.pow_le_pow_right (by norm_num) (by omega)
    calc 2 ^ g * (2 * c) ≤ 2 ^ 7 * (2 * 255) := Nat.mul_le_mul h3 (by omega)
      _ < 2 ^ 16 := by norm_num
  · positivity

theorem rv_lt (l : ℕ) : (if l < 8 then 2 ^ (7 - l) else 0) < BB := by
  split_ifs
  · exact lt_of_le_of_lt (Nat.pow_le_pow_right (by norm_num) (by omega) : 2 ^ (7 - l) ≤ 2 ^ 7) (by decide +kernel)
  · exact BB_pos

theorem bm_lt (p : Prop) [Decidable p] : (if p then BM else 0) < BB := by
  split_ifs
  · exact BM_lt
  · exact BB_pos

theorem wrev_pk (s g Kf c : ℕ) (hs : s + g ≤ 7) :
    wrev s g Kf c = pk (fun k => if k < 8 then wv s g Kf c (7 - k) else 0) 64 := by
  have hRV : RV = pk (fun l => if l < 8 then 2 ^ (7 - l) else 0) 64 :=
    RV_pk.trans (pk_extend (n := 8) (m := 64) (by omega) (fun l h1 h2 => by rw [if_neg (by omega)])).symm
  have hL1 := lanesR_pk (7 - (s + g)) (7 - s) 64 (by omega) (by omega)
  have hL2 := lanesR_pk 0 (7 - (s + g)) 64 (by omega) (by omega)
  have p1 : Nat.land RV (lanesR (7 - (s + g)) (7 - s)) =
      pk (fun l => if 7 - (s + g) ≤ l ∧ l < 7 - s then (if l < 8 then 2 ^ (7 - l) else 0) else 0) 64 := by
    rw [hRV, hL1, pk_land (fun l _ => rv_lt l) (fun l _ => bm_lt _)]
    apply pk_congr; intro l _
    by_cases h : 7 - (s + g) ≤ l ∧ l < 7 - s
    · rw [if_pos h, if_pos h]; exact land_BM _ (rv_lt l)
    · rw [if_neg h, if_neg h, land_def]; simp
  have p2 : Nat.land ONES (lanesR 0 (7 - (s + g))) =
      pk (fun l => if 0 ≤ l ∧ l < 7 - (s + g) then 1 else 0) 64 := by
    rw [ONES_pk, hL2, pk_land (f := fun _ => 1) (fun l _ => show 1 < BB by decide +kernel) (fun l _ => bm_lt _)]
    apply pk_congr; intro l _
    by_cases h : 0 ≤ l ∧ l < 7 - (s + g)
    · rw [if_pos h, if_pos h]; exact land_BM _ (by decide +kernel)
    · rw [if_neg h, if_neg h, land_def]; simp
  have hdiv : ∀ l, l < 64 → 2 ^ s ∣ (if 7 - (s + g) ≤ l ∧ l < 7 - s then (if l < 8 then 2 ^ (7 - l) else 0) else 0) := by
    intro l _
    split_ifs with h1 h2
    · exact pow_dvd_pow 2 (by omega)
    · exact dvd_zero _
    · exact dvd_zero _
  have e : wrev s g Kf c = Nat.add (Nat.mul Kf (Nat.shiftRight (Nat.land RV (lanesR (7 - (s + g)) (7 - s))) s))
      (Nat.mul (Nat.mul (Nat.shiftLeft 1 g) (Nat.mul 2 c)) (Nat.land ONES (lanesR 0 (7 - (s + g))))) := rfl
  rw [e, p1, p2, shr_pk _ _ _ hdiv]
  show Kf * pk _ 64 + (Nat.shiftLeft 1 g * (2 * c)) * pk _ 64 = _
  rw [shl1, mul_comm Kf, pk_mul, mul_comm _ (pk _ 64), pk_mul, pk_add]
  apply pk_congr; intro k _
  beta_reduce
  unfold wv
  by_cases hk : k < 8
  · by_cases h1 : 7 - (s + g) ≤ k ∧ k < 7 - s
    · have hA : s < 7 - k ∧ 7 - k ≤ s + g := by omega
      have hB : ¬ (k < 7 - (s + g)) := by omega
      simp [hk, h1, hA, hB, Nat.pow_div (show s ≤ 7 - k by omega) (show 0 < 2 by norm_num)] <;> ring
    · by_cases h2 : k < 7 - (s + g)
      · have hC : s + g < 7 - k ∧ 7 - k ≤ 7 := by omega
        have hD : ¬ (s < 7 - k ∧ 7 - k ≤ s + g) := by omega
        have h2' : 0 ≤ k ∧ k < 7 - (s + g) := ⟨by omega, h2⟩
        simp only [if_pos hk, if_neg h1, if_pos h2', if_neg hD, if_pos hC]
        simp
      · have hD : ¬ (s < 7 - k ∧ 7 - k ≤ s + g) := by omega
        have hC : ¬ (s + g < 7 - k ∧ 7 - k ≤ 7) := by omega
        have h2' : ¬ (0 ≤ k ∧ k < 7 - (s + g)) := by omega
        simp only [if_pos hk, if_neg h1, if_neg h2', if_neg hD, if_neg hC]
        simp
  · have h3 : ¬ (0 ≤ k ∧ k < 7 - (s + g)) := by omega
    have h4 : ¬ (7 - (s + g) ≤ k ∧ k < 7 - s) := by omega
    simp only [if_neg hk, if_neg h3, if_neg h4]
    simp

end Delta5.Packed
