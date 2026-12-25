import Mathlib
import LRSpectrumFull.Delta5.Packed.S5E

/-!
# Packed.S5F: the pair flags `pairsF` as a lane function
-/

namespace Delta5.Packed

theorem INF_eq : INF = 2 ^ 62 := by decide +kernel

def coefJ (D Kf t j : ℕ) : ℕ := Kf * (D * mOf t j + 1)

theorem coefJ_lt {D Kf : ℕ} (t j : ℕ) (hD : D < 256) (hK : Kf < 256) : coefJ D Kf t j < 2 ^ 49 := by
  have hm := mOf_lt t j
  unfold coefJ
  have h1 : D * mOf t j ≤ 255 * 2 ^ 32 := Nat.mul_le_mul (by omega) hm.le
  have h2 : Kf * (D * mOf t j + 1) ≤ 255 * (255 * 2 ^ 32 + 1) := Nat.mul_le_mul (by omega) (by omega)
  exact lt_of_le_of_lt h2 (by decide +kernel)

theorem flagcol (D Kf M t j : ℕ) (hM : InvM M) (hD : D < 256) (hK : Kf < 256)
    {sg tg : ℕ → ℕ} (hsg : ∀ l, l < 64 → sg l < 2 ^ 100) (hsz : ∀ l, l % 8 ≠ 0 → sg l = 0)
    (htg : ∀ l, l < 64 → tg l < 2 ^ 62) (htz : ∀ l, l % 8 ≠ 0 → tg l = 0) :
    flt (Nat.add (Nat.mul (colv M j) (Nat.mul Kf (Nat.add (Nat.mul D (mOf t j)) 1))) (pk sg 64)) (pk tg 64)
      = pk (fun l => if l % 8 = 0 ∧ coefJ D Kf t j * ln M (l + j) + sg l < tg l then H else 0) 64 := by
  have hc := coefJ_lt (D := D) (Kf := Kf) t j hD hK
  have h1 : Nat.mul (colv M j) (Nat.mul Kf (Nat.add (Nat.mul D (mOf t j)) 1))
      = pk (fun l => (if l % 8 = 0 then ln M (l + j) else 0) * coefJ D Kf t j) 64 := by
    rw [colv_pk]; exact pk_mul _ _ 64
  rw [h1]
  show flt (pk _ 64 + pk sg 64) (pk tg 64) = _
  rw [pk_add]
  have hlt : ∀ l, l < 64 → (if l % 8 = 0 then ln M (l + j) else 0) * coefJ D Kf t j + sg l < H := by
    intro l hl
    have h2 : (if l % 8 = 0 then ln M (l + j) else 0) ≤ 2 ^ 62 := by
      split_ifs
      · exact INF_eq ▸ hM.2 _
      · exact Nat.zero_le _
    have h3 : (if l % 8 = 0 then ln M (l + j) else 0) * coefJ D Kf t j ≤ 2 ^ 62 * 2 ^ 49 :=
      Nat.mul_le_mul h2 hc.le
    have h4 := hsg l hl
    have h5 : 2 ^ 62 * 2 ^ 49 + 2 ^ 100 < H := by decide +kernel
    omega
  rw [flt_pk hlt (fun l hl => lt_of_lt_of_le (htg l hl) (by decide +kernel))]
  apply pk_congr; intro l hl
  by_cases h8 : l % 8 = 0
  · simp only [h8, if_true, true_and, Nat.mul_comm (ln M (l + j))]
  · simp only [h8, if_false, false_and, hsz l h8, htz l h8]; simp

theorem pairsF_pk (D Kf M t : ℕ) (hM : InvM M) (hD : D < 256) (hK : Kf < 256)
    {sg tg : ℕ → ℕ} (hsg : ∀ l, l < 64 → sg l < 2 ^ 100) (hsz : ∀ l, l % 8 ≠ 0 → sg l = 0)
    (htg : ∀ l, l < 64 → tg l < 2 ^ 62) (htz : ∀ l, l % 8 ≠ 0 → tg l = 0) :
    ∀ n, n ≤ 7 → pairsF D Kf M (pk sg 64) (pk tg 64) t n =
      pk (fun l => if l % 8 ≤ n ∧ coefJ D Kf t (l % 8) * ln M l + sg (8 * (l / 8)) < tg (8 * (l / 8)) then H else 0) 64
  | 0, _ => by
      show flt _ _ = _
      rw [flagcol D Kf M t 0 hM hD hK hsg hsz htg htz]
      apply pk_congr; intro l hl
      by_cases h8 : l % 8 = 0
      · have : 8 * (l / 8) = l := by omega
        simp only [h8, this, Nat.add_zero, true_and, le_refl]
      · simp only [h8, false_and, if_false]
        rw [if_neg (by omega)]
  | n + 1, hn => by
      have ih := pairsF_pk D Kf M t hM hD hK hsg hsz htg htz n (by omega)
      show Nat.add (Nat.shiftLeft (flt _ _) (Nat.mul 128 (n + 1))) (pairsF D Kf M (pk sg 64) (pk tg 64) t n) = _
      rw [flagcol D Kf M t (n + 1) hM hD hK hsg hsz htg htz, ih, shl_def, Nat.shiftLeft_eq]
      have e1 : (2 : ℕ) ^ Nat.mul 128 (n + 1) = BB ^ (n + 1) := by
        rw [BBpow_eq]; rfl
      rw [e1, pk_shift, pk_extend (n := 64) (by omega) ?hz]
      show pk _ 64 + pk _ 64 = _
      rw [pk_add]
      · apply pk_congr; intro l hl
        beta_reduce
        by_cases h2 : l % 8 = n + 1
        · have h3 : n + 1 ≤ l := by omega
          have h4 : (l - (n + 1)) % 8 = 0 := by omega
          have h5 : l - (n + 1) + (n + 1) = l := by omega
          have h6 : l - (n + 1) = 8 * (l / 8) := by omega
          have h7 : ¬ (l % 8 ≤ n) := by omega
          rw [h5, h6, h2]
          have h10 : ((8 * (l / 8)) % 8 = 0) := by omega
          by_cases hP : coefJ D Kf t (n + 1) * ln M l + sg (8 * (l / 8)) < tg (8 * (l / 8))
          · simp [hP, h3, h10]
          · simp [hP, h3, h10]
        · have h7 : l % 8 ≤ n + 1 ↔ l % 8 ≤ n := by omega
          have h8 : ¬ ((l - (n + 1)) % 8 = 0 ∧ n + 1 ≤ l) := by omega
          rw [show (if n + 1 ≤ l then (if (l - (n + 1)) % 8 = 0 ∧ coefJ D Kf t (n + 1) * ln M (l - (n + 1) + (n + 1)) + sg (l - (n + 1)) < tg (l - (n + 1)) then H else 0) else 0) = 0 by
            by_cases h9 : n + 1 ≤ l
            · rw [if_pos h9]; exact if_neg (fun hh => h8 ⟨hh.1, h9⟩)
            · rw [if_neg h9]]
          simp only [h7, Nat.zero_add]
      · intro l h1 h2
        beta_reduce
        by_cases h : n + 1 ≤ l
        · rw [if_pos h, if_neg]; intro hh; have := hh.1; omega
        · rw [if_neg h]

end Delta5.Packed
