import Mathlib
import LRSpectrumFull.Delta5.Packed.S6G

/-!
# Packed.S6H: `leafPS_sound`
-/

namespace Delta5.Packed
open Delta5.N7K4 (lgetN Wl wsR Rel NN Caps Valid Hit)

theorem leafPS_sound (D M X t r r2 : ℕ) (hM : InvM M) (z : ℕ → ℝ) (hz0 : z 0 = 1) (hpos : ∀ k, k ≤ 7 → 0 < z k)
    (hVX : Valid X z) (hVL : ValidL M z) (h : leafPS D M X t r = some r2) : Hit D z := by
  obtain ⟨hD256, hD3, hf7, hsh, hm0, hthr, hcap, hrowf⟩ :=
    leafPS_facts D M X t r r2 hM z hVX hpos (fld t 4 4) (fld t 8 4) rfl rfl (Nat.sub 7 (fld t 4 4))
      (Delta5.N7K4.Fast.kfOf D (Nat.sub (fld t 4 4) (fld t 8 4))) (Delta5.N7K4.Fast.cOf D (Nat.sub (fld t 4 4) (fld t 8 4)))
      (cond (Nat.ble 2 (Nat.sub (fld t 4 4) (fld t 8 4))) 0 1) rfl rfl rfl rfl h
  obtain ⟨hgf, hKpos, hk1, hk2⟩ := Delta5.N7K4.shape_facts D (fld t 4 4) (fld t 8 4) hD3 hsh
  have hm0' : lgetN ((List.range 8).map (mOf t)) 0 < 2 := by
    rw [lgetN_range_map (mOf t) 8 0 (by norm_num)]; exact hm0
  generalize fld t 4 4 = f at *
  generalize fld t 8 4 = g at *
  have hKe : Delta5.N7K4.Fast.kfOf D (Nat.sub f g) = Delta5.N7K4.kfOf D (f - g) := rfl
  have hce : Delta5.N7K4.Fast.cOf D (Nat.sub f g) = Delta5.N7K4.cOf D (f - g) := rfl
  have hse : Nat.sub 7 f = 7 - f := rfl
  have hee : cond (Nat.ble 2 (Nat.sub f g)) 0 1 = cond (Nat.ble 2 (f - g)) 0 1 := rfl
  simp only [hKe, hce, hse, hee] at hthr hcap hrowf
  generalize hK : Delta5.N7K4.kfOf D (f - g) = Kf at *
  generalize hC : Delta5.N7K4.cOf D (f - g) = c at *
  generalize hE : cond (Nat.ble 2 (f - g)) 0 1 = e at *
  have hel : e ≤ 1 := by rw [← hE]; cases Nat.ble 2 (f - g) <;> simp
  have hst : (Nat.ble 2 (f - g) = true → e = 0) ∧ (Nat.ble 2 (f - g) = false → e = 1) := by
    rw [← hE]; cases Nat.ble 2 (f - g) <;> simp
  have hs : (7 - f) = 7 - f := rfl
  have hgf' : g ≤ f := hgf
  refine Delta5.N7K4.leaf_core D hD3 f g ((List.range 8).map (mOf t)) z hz0 hpos hf7 hgf' ?_ ?_ ?_ hm0' ?_ ?_
  · rw [hK]; exact hKpos
  · intro h1; rw [hK, hC]; exact hk1 h1
  · intro h2; rw [hK, hC]; exact hk2 h2
  · intro i hi j hj
    have := row_real D M t z hpos hVL hM f g (7 - f) Kf c e hD3 hf7 hgf' rfl hKpos hel hst hthr i j hi hj
      (hrowf i j hi hj)
    rw [hK, hC, lgetN_range_map (mOf t) 8 j (by omega), lgetN_range_map (mOf t) 8 i (by omega)]
    exact this
  · have hfact : ∀ a, 7 - f < a → a ≤ 7 - f + g → sigRef M (7 - f) g Kf c a < thrL D Kf e (7 - f) g t (8 * a) := by
      intro a h1 h2
      have := hcap a h1 h2
      have e1 : 8 * a % 8 = 0 := Nat.mul_mod_right 8 a
      have e2 : 8 * a / 8 = a := Nat.mul_div_cancel_left a (by norm_num)
      rw [if_pos e1, e2] at this
      exact this
    have := caps_all D M t z hpos hVL hM f g (7 - f) Kf c e hD3 hf7 hgf' rfl hKpos hel hst hthr hfact g le_rfl
    rw [hK, hC]
    rwa [show 7 - f + g + 1 - g = 7 - f + 1 by omega] at this

end Delta5.Packed
