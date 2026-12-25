import Mathlib
import LRSpectrumFull.Delta5.N7K4.Leaf3
import LRSpectrumFull.Delta5.Packed.S5J

/-!
# Packed.S5K: the lane facts of a passing `leafPS`
-/

namespace Delta5.Packed
open Delta5.N7K4 (Valid)

theorem thrL_lt (D Kf e s g t l : ℕ) (hD : D < 256) (hK : Kf < 256) (he : e ≤ 1) (hs : s + g ≤ 7) :
    thrL D Kf e s g t l < BB := by
  unfold thrL
  by_cases h8 : l % 8 = 0
  · rw [if_pos h8]
    by_cases h1 : l / 8 ≤ s
    · rw [if_pos h1]; exact thr_lane1_lt hD hK he (mOf_lt t _)
    · rw [if_neg h1]
      by_cases h2 : l / 8 ≤ s + g
      · rw [if_pos h2]
        by_cases ha : l / 8 - s < 8
        · have := thr_lane2_lt (D := D) (Kf := Kf) hD hK ha
          have h3 : 2 ^ (l / 8 - s) * ((D - 2) * Kf * 2 ^ 40) + 1 ≤ 2 ^ 7 * (255 * 255 * 2 ^ 40) + 1 :=
            Nat.add_le_add_right (Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) (by omega))
              (Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) le_rfl)) 1
          have h4 : 2 ^ 7 * (255 * 255 * 2 ^ 40) + 1 < BB := by decide +kernel
          calc (D - 2) * Kf * 2 ^ 40 * 2 ^ (l / 8 - s) + e ≤ 2 ^ (l / 8 - s) * ((D - 2) * Kf * 2 ^ 40) + 1 := by
                rw [Nat.mul_comm ((D - 2) * Kf * 2 ^ 40)]; exact Nat.add_le_add_left he _
            _ < BB := lt_of_le_of_lt h3 h4
        · omega
      · rw [if_neg h2]; exact BB_pos
  · rw [if_neg h8]; exact BB_pos

def sgF (M s g Kf c l : ℕ) : ℕ := if l % 8 = 0 then sigRef M s g Kf c (l / 8) else 0

theorem sgF_lt (M s g Kf c l : ℕ) (hM : InvM M) (hs : s + g ≤ 7) (hK : Kf < 256) (hc : c < 256) :
    sgF M s g Kf c l < 2 ^ 100 := by
  unfold sgF
  by_cases h : l % 8 = 0
  · rw [if_pos h]; exact sigRef_lt _ _ _ _ _ _ hM hs hK hc
  · rw [if_neg h]; exact Nat.two_pow_pos 100

theorem sgF_z (M s g Kf c l : ℕ) (h : l % 8 ≠ 0) : sgF M s g Kf c l = 0 := by
  unfold sgF; rw [if_neg h]

theorem thrL_z (D Kf e s g t l : ℕ) (h : l % 8 ≠ 0) : thrL D Kf e s g t l = 0 := by
  unfold thrL; rw [if_neg h]

theorem leafPS_facts (D M X t r r2 : ℕ) (hM : InvM M) (z : ℕ → ℝ) (hV : Valid X z) (hpos : ∀ k, k ≤ 7 → 0 < z k)
    (f g : ℕ) (hf : fld t 4 4 = f) (hg : fld t 8 4 = g)
    (s Kf c e : ℕ) (hs : s = Nat.sub 7 f)
    (hKf : Kf = Delta5.N7K4.Fast.kfOf D (Nat.sub f g))
    (hc : c = Delta5.N7K4.Fast.cOf D (Nat.sub f g))
    (he : e = cond (Nat.ble 2 (Nat.sub f g)) 0 1)
    (h : leafPS D M X t r = some r2) :
    D < 256 ∧ 3 ≤ D ∧ f ≤ 7 ∧ Delta5.N7K4.Fast.shapeOK D f g = true ∧ mOf t 0 < 2 ∧
    (∀ l, l < 64 → thrL D Kf e s g t l < 2 ^ 62) ∧
    (∀ a, s < a → a ≤ s + g → (if (8 * a) % 8 = 0 then sigRef M s g Kf c ((8 * a) / 8) else 0) < thrL D Kf e s g t (8 * a)) ∧
    (∀ i j, i ≤ s → j ≤ s →
      coefJ D Kf t j * ln M (8 * i + j) + sigRef M s g Kf c i < thrL D Kf e s g t (8 * i) ∨
      ∃ a b : ℕ, 0 < a ∧ z i * (b : ℝ) ≤ (a : ℝ) * z j ∧
        coefJ D Kf t j * a * 2 ^ 40 + (sigRef M s g Kf c i + e) * b < thrL D Kf e s g t (8 * i) * b + e) := by
  unfold leafPS at h
  rw [hf, hg] at h
  by_cases hb : (Nat.ble f 7 && Delta5.N7K4.Fast.shapeOK D f g && Nat.blt (mOf t 0) 2 && Nat.blt D 256 && Nat.ble 3 D) = true
  · rw [hb, cond_true] at h
    unfold leafRS at h
    simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hb
    obtain ⟨⟨⟨⟨hf7, hsh⟩, hm0⟩, hD⟩, hD3⟩ := hb
    obtain ⟨hgf, hKpos, hk1, hk2⟩ := Delta5.N7K4.shape_facts D f g hD3 hsh
    have hs' : s = 7 - f := hs
    have hsg : s + g ≤ 7 := by omega
    have hKlt : Kf < 256 := by
      rw [hKf]; unfold Delta5.N7K4.Fast.kfOf; cases Nat.ble (Nat.sub f g) 1 <;> simp <;> omega
    have hclt : c < 256 := by
      rw [hc]; unfold Delta5.N7K4.Fast.cOf; cases Nat.ble (Nat.sub f g) 1 <;> simp <;> omega
    have hel : e ≤ 1 := by rw [he]; cases Nat.ble 2 (Nat.sub f g) <;> simp
    refine ⟨hD, hD3, hf7, hsh, hm0, ?_⟩
    have hh : leafQS D M X t r s g Kf e (sigv M s g Kf c) (thrv D Kf e s g (msv t s)) = some r2 := by
      subst hs hKf hc he
      exact h
    rw [show sigv M s g Kf c = pk (sgF M s g Kf c) 64 from sigv_pk hM hsg hKlt hclt,
      thrv_pk D _ _ _ _ t hD (by omega) hKlt hel hsg] at hh
    have key := leafQS_facts D M X t r s g Kf e r2 hM hD hKlt hsg z hV hpos
      (sg := sgF M s g Kf c) (tg := thrL D Kf e s g t)
      (fun l _ => sgF_lt M s g Kf c l hM hsg hKlt hclt)
      (fun l hl => sgF_z M s g Kf c l hl)
      (fun l _ => thrL_lt D Kf e s g t l hD hKlt hel hsg)
      (fun l hl => thrL_z D Kf e s g t l hl) hh
    obtain ⟨k1, k2, k3⟩ := key
    refine ⟨k1, k2, fun i j hi hj => ?_⟩
    have e1 : 8 * i % 8 = 0 := Nat.mul_mod_right 8 i
    have e2 : 8 * i / 8 = i := Nat.mul_div_cancel_left i (by norm_num)
    have e3 : sgF M s g Kf c (8 * i) = sigRef M s g Kf c i := by
      unfold sgF; rw [if_pos e1, e2]
    have k4 := k3 i j hi hj
    rw [e3] at k4
    exact k4
  · have hb' := Bool.eq_false_iff.2 hb
    rw [hb'] at h
    simp at h

end Delta5.Packed
