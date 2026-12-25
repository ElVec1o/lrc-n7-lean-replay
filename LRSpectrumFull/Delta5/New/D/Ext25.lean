/-
  New/D/Ext25: PERFECT_A Theorem 2.5 (extremal set of `T_2`, `1/5 < δ ≤ 1/4`), sequence form.
  (necessity)  sorted `(a_k,b_k)` with `τ → H` (no lonely time in `[0,H']` eventually, every `H' < H`)
               have `b_k → b* = (1-δ)/δ` and eventually `a* < a_k < a** + ε`.
  (converse)   every `a0 ∈ [a*, a**]` is the limit of such a sequence with `b_k → b*`.
-/
import LRSpectrumFull.Delta5.New.D.Struct21

open LonelyTime Filter Topology

namespace Delta5.New.D.E25

open Delta5.WorstTime Delta5.WorstTime.Mid Delta5.New.D.S21

noncomputable def bstar (δ : ℝ) : ℝ := (1 - δ) / δ
noncomputable def astar (δ : ℝ) : ℝ := (1 - δ) ^ 2 / (δ * (1 + δ))
noncomputable def astar2 (δ : ℝ) : ℝ := (1 - δ) * (1 + δ) / (δ * (2 - δ))

theorem thr {δ : ℝ} (h5 : 1 / 5 < δ) (h4 : δ ≤ 1 / 4) :
    ∃ H0 : ℝ, H0 < Hmid δ ∧ 0 < H0 ∧ ∀ H, H0 ≤ H → H ≤ Hmid δ →
      δ * (3 - δ) ≤ H * (1 + δ) ∧ δ * (2 - δ) ≤ H * (1 - δ) ∧
      δ * (1 + δ) ^ 2 ≤ H * (1 - δ) ^ 2 ∧
      δ * ((1 + δ) * (2 + δ) + 2 * δ * (1 - δ)) ≤ H * (2 - δ) * (1 - δ) ∧
      H * (1 - δ) ≤ δ * (2 + δ) := by
  have hd1 : 0 < 1 - δ := by linarith
  have hδ0 : 0 < δ := by linarith
  have hH : Hmid δ * (1 - δ) = δ * (2 + δ) := by unfold Hmid; field_simp
  have hHp : 0 < Hmid δ := by unfold Hmid; positivity
  have s1 : (0 : ℝ) < 1 + δ := by linarith
  have s2 : (0 : ℝ) < 2 - δ := by linarith
  have s4 : (0 : ℝ) < (2 - δ) * (1 - δ) := by positivity
  have s3 : (0 : ℝ) < (1 - δ) ^ 2 := by positivity
  have l1 : δ * (3 - δ) / (1 + δ) < Hmid δ := by
    rw [div_lt_iff₀ s1]; nlinarith
  have l2 : δ * (2 - δ) / (1 - δ) < Hmid δ := by
    rw [div_lt_iff₀ hd1]; nlinarith
  have l3 : δ * (1 + δ) ^ 2 / (1 - δ) ^ 2 < Hmid δ := by
    rw [div_lt_iff₀ s3]; nlinarith
  have l4 : δ * ((1 + δ) * (2 + δ) + 2 * δ * (1 - δ)) / ((2 - δ) * (1 - δ)) < Hmid δ := by
    rw [div_lt_iff₀ s4]; nlinarith
  refine ⟨max (max (δ * (3 - δ) / (1 + δ)) (δ * (2 - δ) / (1 - δ)))
      (max (δ * (1 + δ) ^ 2 / (1 - δ) ^ 2)
        (δ * ((1 + δ) * (2 + δ) + 2 * δ * (1 - δ)) / ((2 - δ) * (1 - δ)))),
    max_lt (max_lt l1 l2) (max_lt l3 l4), ?_, ?_⟩
  · refine lt_of_lt_of_le ?_ (le_trans (le_max_right _ _) (le_max_left _ _))
    positivity
  · intro H h0 hH'
    have c1 := (div_le_iff₀ s1).1 (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) h0)
    have c2 := (div_le_iff₀ hd1).1 (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) h0)
    have c3 := (div_le_iff₀ s3).1 (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) h0)
    have c4 := (div_le_iff₀ s4).1 (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) h0)
    refine ⟨c1, c2, c3, by linarith, ?_⟩
    have := mul_le_mul_of_nonneg_right hH' hd1.le
    linarith

theorem nec_one {δ a b H : ℝ} (h5 : 1 / 5 < δ) (h4 : δ ≤ 1 / 4) (ha : 1 ≤ a) (hab : a ≤ b)
    (hh : δ * (3 - δ) ≤ H * (1 + δ) ∧ δ * (2 - δ) ≤ H * (1 - δ) ∧
      δ * (1 + δ) ^ 2 ≤ H * (1 - δ) ^ 2 ∧
      δ * ((1 + δ) * (2 + δ) + 2 * δ * (1 - δ)) ≤ H * (2 - δ) * (1 - δ) ∧
      H * (1 - δ) ≤ δ * (2 + δ))
    (hno : ∀ t, δ ≤ t → t ≤ H → ¬ (Good δ t ∧ Good δ (t * a) ∧ Good δ (t * b))) :
    bstar δ < b ∧ astar δ < a ∧ (2 - δ) * a < (1 + δ) * b ∧ H * b < 2 + δ := by
  obtain ⟨h1, h2, h3, h4', h5'⟩ := hh
  obtain ⟨i, ii, iii, iv, _⟩ := struct21 h5 h4 ha hab h1 h2 h3 h4' h5' hno
  have hδ0 : 0 < δ := by linarith
  refine ⟨?_, ?_, iii, iv⟩
  · unfold bstar; rw [div_lt_iff₀ hδ0]; linarith
  · unfold astar; rw [div_lt_iff₀ (by positivity)]
    have : 0 < 1 - δ := by linarith
    nlinarith

theorem ext_nec {δ : ℝ} (h5 : 1 / 5 < δ) (h4 : δ ≤ 1 / 4) (a b : ℕ → ℝ)
    (ha : ∀ k, 1 ≤ a k) (hab : ∀ k, a k ≤ b k)
    (hτ : ∀ H', H' < Hmid δ → ∀ᶠ k in atTop, ∀ t, 0 ≤ t → t ≤ H' → ¬ LonelyAt δ ![a k, b k] t) :
    Tendsto b atTop (𝓝 (bstar δ)) ∧
      ∀ ε > 0, ∀ᶠ k in atTop, astar δ < a k ∧ a k < astar2 δ + ε := by
  obtain ⟨H0, hH0, hH0p, hthr⟩ := thr h5 h4
  have hδ0 : 0 < δ := by linarith
  have hd1 : 0 < 1 - δ := by linarith
  have hHm : Hmid δ * (1 - δ) = δ * (2 + δ) := by unfold Hmid; field_simp
  -- all five facts at one admissible `H'`
  have key : ∀ H', H0 ≤ H' → H' < Hmid δ → ∀ᶠ k in atTop,
      bstar δ < b k ∧ astar δ < a k ∧ (2 - δ) * a k < (1 + δ) * b k ∧ H' * b k < 2 + δ := by
    intro H' h0 h1
    filter_upwards [hτ H' h1] with k hk
    refine nec_one h5 h4 (ha k) (hab k) (hthr H' h0 h1.le) ?_
    intro t ht0 ht1 hg
    exact hk t (by linarith) ht1 ⟨hg.1, Fin.forall_fin_two.2 ⟨by simpa using hg.2.1, by simpa using hg.2.2⟩⟩
  have hb : Tendsto b atTop (𝓝 (bstar δ)) := by
    rw [tendsto_order]
    constructor
    · intro a' ha'
      filter_upwards [key H0 le_rfl hH0] with k hk using lt_trans ha' hk.1
    · intro a' ha'
      have hbs : bstar δ * δ = 1 - δ := by unfold bstar; field_simp
      have hpos : 0 < a' := by
        have : 0 < bstar δ := by unfold bstar; positivity
        linarith
      have hlt : (2 + δ) / a' < Hmid δ := by
        rw [div_lt_iff₀ hpos]
        have : Hmid δ * bstar δ = 2 + δ := by
          have e : bstar δ = (1 - δ) / δ := rfl
          rw [e]; unfold Hmid; field_simp
        nlinarith [mul_lt_mul_of_pos_left ha' (by unfold Hmid; positivity : 0 < Hmid δ)]
      set H'' := max H0 ((2 + δ) / a') with hH''
      have hlt'' : H'' < Hmid δ := max_lt hH0 hlt
      have hge : (2 + δ) / a' ≤ H'' := le_max_right _ _
      have hH''p : 0 < H'' := lt_of_lt_of_le hH0p (le_max_left _ _)
      filter_upwards [key H'' (le_max_left _ _) hlt''] with k hk
      have h1 : 2 + δ ≤ a' * H'' := by
        rw [div_le_iff₀ hpos] at hge; linarith
      by_contra hc; push Not at hc
      have := mul_le_mul_of_nonneg_left hc hH''p.le
      linarith [hk.2.2.2]
  refine ⟨hb, fun ε hε => ?_⟩
  have hη : 0 < ε * (2 - δ) / (1 + δ) := by
    have : 0 < 2 - δ := by linarith
    positivity
  have hb2 := (tendsto_order.1 hb).2 (bstar δ + ε * (2 - δ) / (1 + δ)) (by linarith)
  filter_upwards [hb2, key H0 le_rfl hH0] with k h1 h2
  refine ⟨h2.2.1, ?_⟩
  have e : astar2 δ = (1 + δ) * bstar δ / (2 - δ) := by
    unfold astar2 bstar; field_simp
  rw [e]
  have h3 := h2.2.2.1
  have s2 : 0 < 2 - δ := by linarith
  have : a k * (2 - δ) < ((1 + δ) * bstar δ / (2 - δ) + ε) * (2 - δ) := by
    have : ((1 + δ) * bstar δ / (2 - δ) + ε) * (2 - δ) = (1 + δ) * bstar δ + ε * (2 - δ) := by
      field_simp
    rw [this]
    have : (1 + δ) * (bstar δ + ε * (2 - δ) / (1 + δ)) = (1 + δ) * bstar δ + ε * (2 - δ) := by
      field_simp
    nlinarith [mul_lt_mul_of_pos_left h1 (by linarith : (0 : ℝ) < 1 + δ)]
  exact lt_of_mul_lt_mul_right this s2.le

/-! ### Converse (Theorem 2.3 with a free interior parameter `m`) -/

theorem lower_param {δ ε m : ℝ} (h5 : 1 / 5 < δ) (h4 : δ ≤ 1 / 4) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (hmL : (1 - δ) / (1 + δ) < m) (hmU : m < (1 + δ) / (2 - δ)) :
    ∀ t, 0 ≤ t → t * ((1 - δ) / (δ * (1 - ε))) < 2 + δ →
      ¬ LonelyAt δ ![(1 - δ) / (δ * (1 - ε)) * m, (1 - δ) / (δ * (1 - ε))] t := by
  have hd1 : 0 < 1 - δ := by linarith
  have hδ0 : 0 < δ := by linarith
  set b : ℝ := (1 - δ) / (δ * (1 - ε)) with hbdef
  have hb0 : 0 < b := by rw [hbdef]; apply div_pos hd1; apply mul_pos hδ0; linarith
  have hε' : (1 - ε) ≠ 0 := by linarith
  have hb : b * (δ * (1 - ε)) = 1 - δ := by rw [hbdef]; field_simp
  have hbδ : 1 - δ < δ * b := by nlinarith
  have hb3 : 3 ≤ b := by nlinarith
  set L : ℝ := (1 - δ) / (1 + δ) with hL
  set U : ℝ := (1 + δ) / (2 - δ) with hU
  have hn1 : (1 + δ) ≠ 0 := by linarith
  have hn2 : (2 - δ) ≠ 0 := by linarith
  have hL1 : L * (1 + δ) = 1 - δ := by rw [hL]; field_simp
  have hU1 : U * (2 - δ) = 1 + δ := by rw [hU]; field_simp
  have hL3 : 3 / 5 ≤ L := by
    rw [hL, le_div_iff₀ (by linarith)]; linarith
  set a : ℝ := b * m with hadef
  have hc1 : (1 - δ) * b < a * (1 + δ) := by
    have : 0 < b * (m - L) := mul_pos hb0 (by linarith)
    have e : (1 - δ) * b = b * L * (1 + δ) := by rw [← hL1]; ring
    rw [e, hadef]; nlinarith
  have hc2 : a * (2 - δ) < (1 + δ) * b := by
    have : 0 < b * (U - m) := mul_pos hb0 (by linarith)
    have e : (1 + δ) * b = b * U * (2 - δ) := by rw [← hU1]; ring
    rw [e, hadef]; nlinarith
  intro t ht0 htb ⟨hg0, hg⟩
  have hga := hg 0
  have hgb := hg 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hga hgb
  by_cases c1 : t < δ
  · exact not_good_of_abs 0 (by rw [Int.cast_zero, sub_zero, abs_of_nonneg ht0]; exact c1) hg0
  push Not at c1
  by_cases c2 : t * b < 1 + δ
  · refine not_good_of_abs 1 ?_ hgb
    rw [Int.cast_one, abs_lt]
    have : δ * b ≤ t * b := mul_le_mul_of_nonneg_right c1 hb0.le
    constructor <;> linarith
  push Not at c2
  have htpos : 0 < t := by
    by_contra hc; push Not at hc
    have : t * b ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc hb0.le
    linarith
  by_cases c3 : t * b ≤ 2 - δ
  · refine not_good_of_abs 1 ?_ hga
    rw [Int.cast_one, abs_lt]
    have h1 := mul_lt_mul_of_pos_left hc1 htpos
    have h2 := mul_lt_mul_of_pos_left hc2 htpos
    have h3 : (1 - δ) * (1 + δ) ≤ (1 - δ) * (t * b) := mul_le_mul_of_nonneg_left c2 hd1.le
    have h4 : (t * b) * (1 + δ) ≤ (2 - δ) * (1 + δ) := mul_le_mul_of_nonneg_right c3 (by linarith)
    constructor
    · by_contra hc; push Not at hc
      have : (t * a - 1) * (1 + δ) ≤ -δ * (1 + δ) := mul_le_mul_of_nonneg_right hc (by linarith)
      linarith
    · by_contra hc; push Not at hc
      have : δ * (2 - δ) ≤ (t * a - 1) * (2 - δ) := mul_le_mul_of_nonneg_right hc (by linarith)
      linarith
  · push Not at c3
    refine not_good_of_abs 2 ?_ hgb
    rw [Int.cast_ofNat, abs_lt]
    constructor <;> linarith

#print axioms ext_nec
#print axioms lower_param

end Delta5.New.D.E25
