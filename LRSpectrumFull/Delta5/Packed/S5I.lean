import Mathlib
import LRSpectrumFull.Delta5.Packed.Core2
import LRSpectrumFull.Delta5.Packed.S5H

/-!
# Packed.S5I: the corrected fix tokens
-/

namespace Delta5.Packed
open Delta5.N7K4 (Valid)

theorem fld_lt3 (u o : ℕ) : fld u o 3 < 8 := by
  have := fld_lt u o 3; simpa using this

theorem ln_single_H (k l : ℕ) (hk : k < 64) :
    ln (Nat.shiftLeft H (Nat.mul 128 k)) l = if l = k then H else 0 := by
  have e : Nat.shiftLeft H (Nat.mul 128 k) = H * BB ^ k := by
    rw [shl_def, Nat.shiftLeft_eq, BBpow_eq]; rfl
  rw [e, single_lane H k hk]
  by_cases hl : l < 64
  · rw [ln_pk_of_lt (fun l _ => by split_ifs <;> [exact H_lt; exact BB_pos]) hl]
  · rw [ln_zero_of_lt (pk_lt 64 (fun l _ => by split_ifs <;> [exact H_lt; exact BB_pos])) (by omega)]
    rw [if_neg (by omega)]

theorem fix1S_spec (D Kf X sig thr t s e u : ℕ) (z : ℕ → ℝ) (hV : Valid X z) (hpos : ∀ k, k ≤ 7 → 0 < z k) (l : ℕ)
    (h : ln (fix1S D Kf X sig thr t s e u) l ≠ 0) :
    ∃ i j : ℕ, i = fld u 0 3 ∧ j = fld u 4 3 ∧ l = 8 * i + j ∧ i ≤ s ∧ j ≤ s ∧ ∃ a b : ℕ, 0 < a ∧
      z i * (b : ℝ) ≤ (a : ℝ) * z j ∧
      coefJ D Kf t j * a * 2 ^ 40 + (ln sig (8 * i) + e) * b < ln thr (8 * i) * b + e := by
  unfold fix1S at h
  cases hp : pathG X (fld u 4 3) (fld u 8 4) (fld u 0 3) (Nat.shiftRight u 12) 1 1 with
  | none => rw [hp] at h; simp [ln] at h
  | some PQ =>
    rw [hp] at h
    simp only at h
    by_cases hc : (Nat.ble (fld u 0 3) s && Nat.ble (fld u 4 3) s &&
        Nat.blt (Nat.add (Nat.mul (Nat.mul (Nat.mul Kf (Nat.add (Nat.mul D (mOf t (fld u 4 3))) 1)) PQ.1) ONEK)
                  (Nat.mul (Nat.add (lane sig (Nat.mul 8 (fld u 0 3))) e) PQ.2))
                (Nat.add (Nat.mul (lane thr (Nat.mul 8 (fld u 0 3))) PQ.2) e)) = true
    · rw [hc] at h
      simp only [cond_true] at h
      have hi := fld_lt3 u 0
      have hj := fld_lt3 u 4
      rw [ln_single_H _ _ (by show 8 * fld u 0 3 + fld u 4 3 < 64; omega)] at h
      have hl : l = 8 * fld u 0 3 + fld u 4 3 := by
        by_contra hne; exact h (if_neg (by exact hne))
      simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hc
      obtain ⟨⟨hs1, hs2⟩, hlt⟩ := hc
      obtain ⟨a, b, ha, hP, hQ, hz⟩ := pathG_sound X z hV hpos (fld u 4 3) hj (fld u 8 4) (fld u 0 3) (Nat.shiftRight u 12) 1 1
        PQ.1 PQ.2 hi (by rw [← hp])
      refine ⟨fld u 0 3, fld u 4 3, rfl, rfl, hl, hs1, hs2, a, b, ha, hz, ?_⟩
      rw [lane_eq, lane_eq] at hlt
      rw [hP, hQ] at hlt
      simpa [coefJ, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm, ONEK, add_assoc] using hlt
    · have hc' : (Nat.ble (fld u 0 3) s && Nat.ble (fld u 4 3) s &&
        Nat.blt (Nat.add (Nat.mul (Nat.mul (Nat.mul Kf (Nat.add (Nat.mul D (mOf t (fld u 4 3))) 1)) PQ.1) ONEK)
                  (Nat.mul (Nat.add (lane sig (Nat.mul 8 (fld u 0 3))) e) PQ.2))
                (Nat.add (Nat.mul (lane thr (Nat.mul 8 (fld u 0 3))) PQ.2) e)) = false := Bool.eq_false_iff.2 hc
      rw [hc'] at h
      simp [ln] at h

end Delta5.Packed
