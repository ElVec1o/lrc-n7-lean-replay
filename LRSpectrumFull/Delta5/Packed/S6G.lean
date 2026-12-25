import Mathlib
import LRSpectrumFull.Delta5.Packed.S6F

/-!
# Packed.S6G: the cap inequalities (`Caps`)
-/

namespace Delta5.Packed
open Delta5.N7K4 (lgetN Wl wsR Rel NN Caps)

theorem cap_one (D M t : ℕ) (z : ℕ → ℝ) (hpos : ∀ k, k ≤ 7 → 0 < z k) (hVL : ValidL M z) (hM : InvM M)
    (f g s Kf c e : ℕ) (hD3 : 3 ≤ D) (hf : f ≤ 7) (hgf : g ≤ f) (hs : s = 7 - f) (hKpos : 0 < Kf)
    (he : e ≤ 1) (hst : (Nat.ble 2 (f - g) = true → e = 0) ∧ (Nat.ble 2 (f - g) = false → e = 1))
    (hthr : ∀ l, l < 64 → thrL D Kf e s g t l < 2 ^ 62)
    (u : ℕ) (hu : u < g)
    (hfact : sigRef M s g Kf c (s + g - u) < thrL D Kf e s g t (8 * (s + g - u))) :
    Rel (Nat.ble 2 (f - g)) (NN (1 / (D : ℝ)) (2 * (c : ℝ) / ((D : ℝ) * Kf)) z (f - g) u (s + g - u + 1))
      ((1 - 2 * (1 / (D : ℝ))) / z (s + g - u)) := by
  set a := s + g - u with ha
  have ha1 : s < a := by omega
  have ha2 : a ≤ s + g := by omega
  have hua : s + g - a = u := by omega
  have hza : 0 < z a := hpos a (by omega)
  rw [Delta5.N7K4.NN_eq z D Kf c (by omega) hKpos]
  rw [thrL_cap D Kf e s g t a ha1 ha2] at hfact
  have hthrA := hthr (8 * a) (by omega)
  rw [thrL_cap D Kf e s g t a ha1 ha2] at hthrA
  have hS62 : sigRef M s g Kf c a < 2 ^ 62 := lt_trans hfact hthrA
  have hlb := S_lb M s g Kf c a z hpos hVL hM (by omega) hS62
  rw [Wr_cap z s g Kf c f a hf hgf hs ha1 ha2, hua] at hlb
  have h2a : (0 : ℝ) < 2 ^ (a - s) := by positivity
  have h240 : (0 : ℝ) < 2 ^ 40 := by positivity
  have hD2 : (((D - 2 : ℕ)) : ℝ) = (D : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega)]; norm_num
  refine rel_cap D Kf hD3 hKpos (z a) _ hza _ ?_ ?_
  · intro h
    have he0 := hst.1 h
    subst he0
    have h1 : ((sigRef M s g Kf c a : ℕ) : ℝ) < (((D - 2) * Kf * 2 ^ 40 * 2 ^ (a - s) + 0 : ℕ) : ℝ) := by exact_mod_cast hfact
    push_cast at h1
    rw [hD2] at h1
    have h3 : (2 : ℝ) ^ (a - s) * 2 ^ 40 * (z a * wsR z (a + 1) (Wl Kf c u (f - g))) < 2 ^ (a - s) * 2 ^ 40 * (((D : ℝ) - 2) * Kf) := by
      nlinarith
    exact lt_of_mul_lt_mul_left h3 (by positivity)
  · intro h
    have he1 := hst.2 h
    subst he1
    have h0 : sigRef M s g Kf c a ≤ (D - 2) * Kf * 2 ^ 40 * 2 ^ (a - s) := by omega
    have h1 : ((sigRef M s g Kf c a : ℕ) : ℝ) ≤ (((D - 2) * Kf * 2 ^ 40 * 2 ^ (a - s) : ℕ) : ℝ) := by exact_mod_cast h0
    push_cast at h1
    rw [hD2] at h1
    have h3 : (2 : ℝ) ^ (a - s) * 2 ^ 40 * (z a * wsR z (a + 1) (Wl Kf c u (f - g))) ≤ 2 ^ (a - s) * 2 ^ 40 * (((D : ℝ) - 2) * Kf) := by
      nlinarith
    exact le_of_mul_le_mul_left h3 (by positivity)

theorem caps_all (D M t : ℕ) (z : ℕ → ℝ) (hpos : ∀ k, k ≤ 7 → 0 < z k) (hVL : ValidL M z) (hM : InvM M)
    (f g s Kf c e : ℕ) (hD3 : 3 ≤ D) (hf : f ≤ 7) (hgf : g ≤ f) (hs : s = 7 - f) (hKpos : 0 < Kf)
    (he : e ≤ 1) (hst : (Nat.ble 2 (f - g) = true → e = 0) ∧ (Nat.ble 2 (f - g) = false → e = 1))
    (hthr : ∀ l, l < 64 → thrL D Kf e s g t l < 2 ^ 62)
    (hfact : ∀ a, s < a → a ≤ s + g → sigRef M s g Kf c a < thrL D Kf e s g t (8 * a)) :
    ∀ u, u ≤ g → Caps (1 / (D : ℝ)) (2 * (c : ℝ) / ((D : ℝ) * Kf)) z (Nat.ble 2 (f - g)) (f - g) u (s + g + 1 - u) := by
  intro u
  induction u with
  | zero => intro _; trivial
  | succ u ih =>
    intro hu
    have hk : s + g + 1 - (u + 1) = s + g - u := by omega
    rw [hk]
    show Rel (Nat.ble 2 (f - g)) (NN (1 / (D : ℝ)) (2 * (c : ℝ) / ((D : ℝ) * Kf)) z (f - g) u (s + g - u + 1))
        ((1 - 2 * (1 / (D : ℝ))) / z (s + g - u)) ∧
      Caps (1 / (D : ℝ)) (2 * (c : ℝ) / ((D : ℝ) * Kf)) z (Nat.ble 2 (f - g)) (f - g) u (s + g - u + 1)
    refine ⟨cap_one D M t z hpos hVL hM f g s Kf c e hD3 hf hgf hs hKpos he hst hthr u (by omega)
      (hfact _ (by omega) (by omega)), ?_⟩
    have := ih (by omega)
    rwa [show s + g + 1 - u = s + g - u + 1 by omega] at this

end Delta5.Packed
