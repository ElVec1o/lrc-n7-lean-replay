import Mathlib
import LRSpectrumFull.Delta5.Packed.S6E

/-!
# Packed.S6F: `row_real` and `cap_real`
-/

namespace Delta5.Packed
open Delta5.N7K4 (lgetN Wl wsR Rel)

theorem Wr_nonneg (z : ℕ → ℝ) (hpos : ∀ k, k ≤ 7 → 0 < z k) (s g Kf c a : ℕ) : 0 ≤ Wr z s g Kf c a := by
  unfold Wr
  apply Finset.sum_nonneg
  intro b hb
  have := Finset.mem_range.1 hb
  split_ifs
  · have := hpos b (by omega)
    positivity
  · exact le_refl _

theorem row_real (D M t : ℕ) (z : ℕ → ℝ) (hpos : ∀ k, k ≤ 7 → 0 < z k) (hVL : ValidL M z) (hM : InvM M)
    (f g s Kf c e : ℕ) (hD3 : 3 ≤ D) (hf : f ≤ 7) (hgf : g ≤ f) (hs : s = 7 - f) (hKpos : 0 < Kf)
    (he : e ≤ 1) (hst : (Nat.ble 2 (f - g) = true → e = 0) ∧ (Nat.ble 2 (f - g) = false → e = 1))
    (hthr : ∀ l, l < 64 → thrL D Kf e s g t l < 2 ^ 62)
    (i j : ℕ) (hi : i ≤ s) (hj : j ≤ s)
    (hfact : coefJ D Kf t j * ln M (8 * i + j) + sigRef M s g Kf c i < thrL D Kf e s g t (8 * i) ∨
      ∃ a b : ℕ, 0 < a ∧ z i * (b : ℝ) ≤ (a : ℝ) * z j ∧
        coefJ D Kf t j * a * 2 ^ 40 + (sigRef M s g Kf c i + e) * b < thrL D Kf e s g t (8 * i) * b + e) :
    Rel (Nat.ble 2 (f - g)) (((mOf t j : ℝ) + 1 / (D : ℝ)) / z j + wsR z (s + 1) (Wl Kf c g (f - g)) / ((D : ℝ) * Kf))
      (((mOf t i : ℝ) + 1 - 1 / (D : ℝ)) / z i) := by
  have hWr := Wr_row z s g Kf c f i hf hgf hs hi
  have hW0 : 0 ≤ wsR z (s + 1) (Wl Kf c g (f - g)) := by rw [← hWr]; exact Wr_nonneg z hpos s g Kf c i
  have hzi : 0 < z i := hpos i (by omega)
  have hzj : 0 < z j := hpos j (by omega)
  have hc0 : 0 < coefJ D Kf t j := Nat.mul_pos hKpos (Nat.succ_pos _)
  have hthr8 := hthr (8 * i) (by omega)
  have hT : thrL D Kf e s g t (8 * i) = (Kf * D * mOf t i + Kf * (D - 1)) * 2 ^ 40 + e := by
    rw [thrL_row D Kf e s g t i hi]; ring
  rw [hT] at hthr8 hfact
  have hS62 : sigRef M s g Kf c i < 2 ^ 62 := by
    rcases hfact with hl | ⟨a, b, ha, hz, hn⟩
    · omega
    · by_contra hge
      push_neg at hge
      have hge' : (Kf * D * mOf t i + Kf * (D - 1)) * 2 ^ 40 + e ≤ sigRef M s g Kf c i := le_of_lt (lt_of_lt_of_le hthr8 hge)
      have h1 : 1 ≤ coefJ D Kf t j * a * 2 ^ 40 := by
        have : 1 ≤ coefJ D Kf t j * a := Nat.mul_pos hc0 ha
        calc 1 ≤ coefJ D Kf t j * a := this
          _ ≤ coefJ D Kf t j * a * 2 ^ 40 := Nat.le_mul_of_pos_right _ (by positivity)
      have h2 : ((Kf * D * mOf t i + Kf * (D - 1)) * 2 ^ 40 + e + e) * b ≤ (sigRef M s g Kf c i + e) * b :=
        Nat.mul_le_mul_right b (Nat.add_le_add_right hge' e)
      nlinarith
  have hSW : (2 : ℝ) ^ 40 * z i * wsR z (s + 1) (Wl Kf c g (f - g)) ≤ (sigRef M s g Kf c i : ℝ) := by
    rw [← hWr]; exact S_lb M s g Kf c i z hpos hVL hM (by omega) hS62
  have hcore : (e = 0 → (coefJ D Kf t j : ℝ) * (z i / z j) + z i * wsR z (s + 1) (Wl Kf c g (f - g))
        < ((Kf * D * mOf t i + Kf * (D - 1) : ℕ) : ℝ)) ∧
      (e = 1 → (coefJ D Kf t j : ℝ) * (z i / z j) + z i * wsR z (s + 1) (Wl Kf c g (f - g))
        ≤ ((Kf * D * mOf t i + Kf * (D - 1) : ℕ) : ℝ)) := by
    rcases hfact with hl | ⟨a, b, ha, hz, hn⟩
    · have hV : ln M (8 * i + j) < 2 ^ 62 :=
        lt_of_le_of_lt (le_trans (Nat.le_mul_of_pos_left _ hc0) (Nat.le_add_right _ _)) (lt_trans hl hthr8)
      have hv := hVL (8 * i + j) (by omega) (INF_eq ▸ hV)
      have e1 : (8 * i + j) / 8 = i := by omega
      have e2 : (8 * i + j) % 8 = j := by omega
      rw [e1, e2] at hv
      have hv' : (2 : ℝ) ^ 40 * (z i / z j) ≤ (ln M (8 * i + j) : ℝ) := by
        rw [← mul_div_assoc, div_le_iff₀ hzj]; linarith
      exact row_core (coefJ D Kf t j) (Kf * D * mOf t i + Kf * (D - 1)) e 0 0 (sigRef M s g Kf c i)
        (ln M (8 * i + j)) (z i) (z j) _ hzi hzj hW0 hc0 he hSW (Or.inl ⟨hl, hv'⟩)
    · exact row_core (coefJ D Kf t j) (Kf * D * mOf t i + Kf * (D - 1)) e a b (sigRef M s g Kf c i)
        (ln M (8 * i + j)) (z i) (z j) _ hzi hzj hW0 hc0 he hSW (Or.inr ⟨ha, hz, hn⟩)
  have ec : (coefJ D Kf t j : ℝ) = Kf * (D * mOf t j + 1) := by unfold coefJ; push_cast; ring
  have eT : ((Kf * D * mOf t i + Kf * (D - 1) : ℕ) : ℝ) = Kf * (D * mOf t i + (D - 1)) := by
    push_cast [Nat.cast_sub (show 1 ≤ D by omega)]; ring
  refine rel_row D Kf (mOf t i) (mOf t j) hD3 hKpos (z i) (z j) _ hzi hzj _ ?_ ?_
  · intro h
    have := hcore.1 (hst.1 h)
    rw [ec, eT] at this; exact this
  · intro h
    have := hcore.2 (hst.2 h)
    rw [ec, eT] at this; exact this

end Delta5.Packed
