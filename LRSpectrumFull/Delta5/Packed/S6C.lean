import Mathlib
import LRSpectrumFull.Delta5.Packed.S6B

/-!
# Packed.S6C: lane bounds give real row-sum bounds
-/

namespace Delta5.Packed
open Delta5.N7K4 (lgetN)

/-- `Σ_{b > a} wv_b / z_b` -/
noncomputable def Wr (z : ℕ → ℝ) (s g Kf c a : ℕ) : ℝ :=
  ∑ b ∈ Finset.range 8, if a < b then (wv s g Kf c b : ℝ) / z b else 0

theorem S_lb (M s g Kf c a : ℕ) (z : ℕ → ℝ) (hpos : ∀ k, k ≤ 7 → 0 < z k) (hV : ValidL M z) (hM : InvM M)
    (ha : a < 8) (hS : sigRef M s g Kf c a < 2 ^ 62) :
    (2 : ℝ) ^ 40 * z a * Wr z s g Kf c a ≤ (sigRef M s g Kf c a : ℝ) := by
  unfold Wr sigRef
  rw [Finset.mul_sum]
  push_cast
  apply Finset.sum_le_sum
  intro b hb
  have hb8 := Finset.mem_range.1 hb
  by_cases hab : a < b
  · rw [if_pos hab, if_pos hab]
    by_cases hw : wv s g Kf c b = 0
    · rw [hw]; simp
    · have hw1 : 1 ≤ wv s g Kf c b := Nat.one_le_iff_ne_zero.2 hw
      have hle : (ln M (8 * a + b)) * wv s g Kf c b ≤ sigRef M s g Kf c a := by
        unfold sigRef
        have := Finset.single_le_sum (f := fun b => (if a < b then ln M (8 * a + b) else 0) * wv s g Kf c b)
          (fun _ _ => Nat.zero_le _) hb
        simpa [hab] using this
      have hlt : ln M (8 * a + b) < INF := by
        have : ln M (8 * a + b) ≤ ln M (8 * a + b) * wv s g Kf c b := Nat.le_mul_of_pos_right _ hw1
        have h62 : INF = 2 ^ 62 := INF_eq
        omega
      have hv := hV (8 * a + b) (by omega) hlt
      have e1 : (8 * a + b) / 8 = a := by omega
      have e2 : (8 * a + b) % 8 = b := by omega
      rw [e1, e2] at hv
      have hzb : 0 < z b := hpos b (by omega)
      have hza : 0 < z a := hpos a (by omega)
      have hwR : (0 : ℝ) ≤ (wv s g Kf c b : ℝ) := Nat.cast_nonneg _
      calc (2 : ℝ) ^ 40 * z a * ((wv s g Kf c b : ℝ) / z b) = ((2 : ℝ) ^ 40 * z a / z b) * (wv s g Kf c b : ℝ) := by
            field_simp
        _ ≤ (ln M (8 * a + b) : ℝ) * (wv s g Kf c b : ℝ) := by
            apply mul_le_mul_of_nonneg_right _ hwR
            rw [div_le_iff₀ hzb]; linarith
  · rw [if_neg hab, if_neg hab]; simp

theorem sum8_tail (F : ℕ → ℝ) (a : ℕ) (ha : a ≤ 7) :
    ∑ b ∈ Finset.range 8, (if a < b then F b else 0) = ∑ t ∈ Finset.range (7 - a), F (a + 1 + t) := by
  have h8 : 8 = (a + 1) + (7 - a) := by omega
  rw [h8, Finset.sum_range_add]
  have h0 : ∑ x ∈ Finset.range (a + 1), (if a < x then F x else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro x hx
    have := Finset.mem_range.1 hx
    rw [if_neg (by omega)]
  rw [h0, zero_add]
  apply Finset.sum_congr rfl
  intro t _
  rw [if_pos (by omega)]

theorem wv_eq_Wl (s g Kf c f : ℕ) (hf : f ≤ 7) (hgf : g ≤ f) (hs : s = 7 - f) (t : ℕ) (ht : t < f) :
    (wv s g Kf c (s + 1 + t) : ℝ) = (lgetN (Delta5.N7K4.Wl Kf c g (f - g)) t : ℝ) := by
  rw [lgetN_Wl]
  unfold wv
  by_cases h1 : t < g
  · rw [if_pos h1, if_pos ⟨by omega, by omega⟩]
    rw [show s + 1 + t - s = t + 1 by omega]; push_cast; ring
  · rw [if_neg h1, if_pos (show t < g + (f - g) by omega), if_neg (by omega),
      if_pos ⟨by omega, by omega⟩]

theorem Wr_row (z : ℕ → ℝ) (s g Kf c f i : ℕ) (hf : f ≤ 7) (hgf : g ≤ f) (hs : s = 7 - f) (hi : i ≤ s) :
    Wr z s g Kf c i = Delta5.N7K4.wsR z (s + 1) (Delta5.N7K4.Wl Kf c g (f - g)) := by
  unfold Wr
  have e1 : ∀ b, (if i < b then (wv s g Kf c b : ℝ) / z b else 0) = (if s < b then (wv s g Kf c b : ℝ) / z b else 0) := by
    intro b
    by_cases h : s < b
    · rw [if_pos h, if_pos (by omega)]
    · have hw : wv s g Kf c b = 0 := by
        unfold wv; rw [if_neg (fun hh => h hh.1), if_neg (fun hh => by omega)]
      rw [hw]; simp
  simp only [e1]
  rw [sum8_tail (fun b => (wv s g Kf c b : ℝ) / z b) s (by omega), wsR_sum, Wl_length']
  have : 7 - s = g + (f - g) := by omega
  rw [this, show g + (f - g) = f by omega]
  apply Finset.sum_congr rfl
  intro t ht
  have ht' := Finset.mem_range.1 ht
  rw [wv_eq_Wl s g Kf c f hf hgf hs t ht']

theorem wv_eq_Wl_cap (s g Kf c f a : ℕ) (hf : f ≤ 7) (hgf : g ≤ f) (hs : s = 7 - f) (ha1 : s < a) (ha2 : a ≤ s + g)
    (t : ℕ) (ht : t < s + g - a + (f - g)) :
    (wv s g Kf c (a + 1 + t) : ℝ) = (2 : ℝ) ^ (a - s) * (lgetN (Delta5.N7K4.Wl Kf c (s + g - a) (f - g)) t : ℝ) := by
  rw [lgetN_Wl]
  unfold wv
  by_cases h1 : t < s + g - a
  · rw [if_pos h1, if_pos ⟨by omega, by omega⟩]
    rw [show a + 1 + t - s = (a - s) + (t + 1) by omega]; push_cast; ring
  · rw [if_neg h1, if_pos ht, if_neg (by omega), if_pos ⟨by omega, by omega⟩]
    have : g = (a - s) + (s + g - a) := by omega
    conv_lhs => rw [this]
    push_cast; ring

theorem Wr_cap (z : ℕ → ℝ) (s g Kf c f a : ℕ) (hf : f ≤ 7) (hgf : g ≤ f) (hs : s = 7 - f) (ha1 : s < a) (ha2 : a ≤ s + g) :
    Wr z s g Kf c a = (2 : ℝ) ^ (a - s) * Delta5.N7K4.wsR z (a + 1) (Delta5.N7K4.Wl Kf c (s + g - a) (f - g)) := by
  unfold Wr
  rw [sum8_tail (fun b => (wv s g Kf c b : ℝ) / z b) a (by omega), wsR_sum, Wl_length', Finset.mul_sum]
  have : 7 - a = s + g - a + (f - g) := by omega
  rw [this]
  apply Finset.sum_congr rfl
  intro t ht
  have ht' := Finset.mem_range.1 ht
  rw [wv_eq_Wl_cap s g Kf c f a hf hgf hs ha1 ha2 t ht']
  ring

end Delta5.Packed
