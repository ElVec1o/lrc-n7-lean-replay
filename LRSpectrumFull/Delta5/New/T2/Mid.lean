/-
  New/T2/Mid: `T_2(δ) = δ(2+δ)/(1-δ)` for `1/5 < δ ≤ 1/4` (PERFECT_A, Theorems 2.2 and 2.3,
  with the referee's repaired range for ε in the lower bound: ε < 2δ/(1+δ)).
  Upper bound: every `(a,b) ∈ [1,∞)^2` has a lonely time `≤ H`  (Lemma 2.1 at `H' = H`).
  Lower bound: for `T < H` the pair `(a, b_ε)` has no lonely time in `[0,T]`.
-/
import LRSpectrumFull.Delta5.WorstTime.Basic
import LRSpectrumFull.Delta5.New.T2.NonAttain

open LonelyTime

namespace Delta5.WorstTime.Mid

/-- `H(δ) = δ(2+δ)/(1-δ)`. -/
noncomputable def Hmid (δ : ℝ) : ℝ := δ * (2 + δ) / (1 - δ)

/-- A closed interval of times at which a runner of speed `b` is never good lies, in the
`b`-picture, inside a single bad arc `(n-δ, n+δ)`. -/
theorem arc_block {δ b p q : ℝ} (hb : 0 < b) (hδ : 2 * δ ≤ 1) (hpq : p ≤ q)
    (hbad : ∀ t, p ≤ t → t ≤ q → ¬ Good δ (t * b)) :
    ∃ n : ℤ, (n : ℝ) - δ < p * b ∧ q * b < n + δ := by
  obtain ⟨n, hn⟩ := NonAttain.not_good_iff.1 (hbad p le_rfl hpq)
  rw [abs_lt] at hn
  refine ⟨n, by linarith [hn.1], ?_⟩
  by_contra hc
  push Not at hc
  set s := ((n : ℝ) + δ) / b with hs
  have hsb : s * b = n + δ := by rw [hs]; field_simp
  have hps : p < s := by
    rw [hs, lt_div_iff₀ hb]; linarith [hn.2]
  have hsq : s ≤ q := by
    rw [hs, div_le_iff₀ hb]; linarith
  exact hbad s hps.le hsq (by rw [hsb]; exact good_of_icc n le_rfl (by linarith))

/-! ### Lower bound (Theorem 2.3 with `ε` small) -/

theorem lower_mid {δ : ℝ} (h5 : 1 / 5 < δ) (h4 : δ ≤ 1 / 4) :
    LowerBound 2 δ (Hmid δ) := by
  intro T hT
  have hd1 : 0 < 1 - δ := by linarith
  have hδ0 : 0 < δ := by linarith
  have hHpos : 0 < Hmid δ := by unfold Hmid; positivity
  have hH : Hmid δ * (1 - δ) = δ * (2 + δ) := by unfold Hmid; field_simp
  set H := Hmid δ with hHdef
  set ε : ℝ := min (1 / 2) ((H - T) / (2 * H)) with hε
  have hε0 : 0 < ε := lt_min (by norm_num) (by apply div_pos <;> linarith)
  have hε1 : ε ≤ 1 / 2 := min_le_left _ _
  have hε2 : ε ≤ (H - T) / (2 * H) := min_le_right _ _
  have hεH : ε * (2 * H) ≤ H - T := (le_div_iff₀ (by linarith : 0 < 2 * H)).1 hε2
  have hTH : T < H * (1 - ε) := by nlinarith
  set b : ℝ := (1 - δ) / (δ * (1 - ε)) with hbdef
  have hb0 : 0 < b := by rw [hbdef]; apply div_pos hd1; apply mul_pos hδ0; linarith
  have hε' : (1 - ε) ≠ 0 := by linarith
  have hb : b * (δ * (1 - ε)) = 1 - δ := by rw [hbdef]; field_simp
  have hbδ : 1 - δ < δ * b := by nlinarith
  have hb3 : 3 ≤ b := by nlinarith
  have hHb : H * (1 - ε) * b = 2 + δ := by
    have e : δ * (H * (1 - ε) * b) = δ * (2 + δ) := by linear_combination H * hb + hH
    exact mul_left_cancel₀ hδ0.ne' e
  have hTb : T * b < 2 + δ := by
    rw [← hHb]; exact mul_lt_mul_of_pos_right hTH hb0
  set L : ℝ := (1 - δ) / (1 + δ) with hL
  set U : ℝ := (1 + δ) / (2 - δ) with hU
  have hn1 : (1 + δ) ≠ 0 := by linarith
  have hn2 : (2 - δ) ≠ 0 := by linarith
  have hL1 : L * (1 + δ) = 1 - δ := by rw [hL]; field_simp
  have hU1 : U * (2 - δ) = 1 + δ := by rw [hU]; field_simp
  have hLU : L < U := by
    rw [hL, hU, div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith
  have hL3 : 3 / 5 ≤ L := by
    rw [hL, le_div_iff₀ (by linarith)]; linarith
  set m : ℝ := (L + U) / 2 with hm
  set a : ℝ := b * m with hadef
  have hc1 : (1 - δ) * b < a * (1 + δ) := by
    have : 0 < b * (m - L) := mul_pos hb0 (by rw [hm]; linarith)
    have e : (1 - δ) * b = b * L * (1 + δ) := by rw [← hL1]; ring
    rw [e, hadef]; nlinarith
  have hc2 : a * (2 - δ) < (1 + δ) * b := by
    have : 0 < b * (U - m) := mul_pos hb0 (by rw [hm]; linarith)
    have e : (1 + δ) * b = b * U * (2 - δ) := by rw [← hU1]; ring
    rw [e, hadef]; nlinarith
  have hmL : L < m := by rw [hm]; linarith
  have hapos : 0 < a := by rw [hadef]; apply mul_pos hb0; linarith
  have ha1 : 1 ≤ a := by rw [hadef]; nlinarith
  refine ⟨![a, b], ?_, ?_⟩
  · intro i; fin_cases i <;> simp <;> linarith
  · intro t ht0 htT ⟨hg0, hg⟩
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
      have : t * b ≤ T * b := mul_le_mul_of_nonneg_right htT hb0.le
      constructor <;> linarith

#print axioms lower_mid

end Delta5.WorstTime.Mid
