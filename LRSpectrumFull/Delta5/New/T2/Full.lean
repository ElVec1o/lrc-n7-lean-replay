/-
  New/T2/Full: `T_2(δ)` for every `δ` (PERFECT_A, Theorem 2.4), with the project's `worstTime`.
    * `0 < δ ≤ 1/5`:   `T_2(δ) = δ R^2`   (Theorem T, `LonelyTime.theorem_T`)
    * `1/5 < δ ≤ 1/4`: `T_2(δ) = δ(2+δ)/(1-δ)`   (Upper + Mid)
    * `δ > 1/4`:       no upper bound at all   (Top)
    * jump at `1/5`:   `T_2(1/5) = 9/20`, right limit `11/20`.
-/
import LRSpectrumFull.Delta5.New.T2.Upper
import LRSpectrumFull.Delta5.New.T2.Top
import LRSpectrumFull.Delta5.WorstTime.T2

open LonelyTime Filter Topology

namespace Delta5.WorstTime.Full

open Delta5.WorstTime.Mid

theorem worstTime_two_mid {δ : ℝ} (h5 : 1 / 5 < δ) (h4 : δ ≤ 1 / 4) :
    worstTime 2 δ = δ * (2 + δ) / (1 - δ) :=
  worstTime_eq (Upper.upper_mid h5 h4) (lower_mid h5 h4)

theorem worstTime_two_low {δ : ℝ} (h0 : 0 < δ) (h5 : δ ≤ 1 / 5) :
    worstTime 2 δ = δ * R δ ^ 2 := by
  have h1 : δ < 1 := by linarith
  have hS : R δ ^ 2 ≤ (2 - δ) / (1 - δ) := by
    unfold R
    rw [div_pow, div_le_div_iff₀ (by nlinarith) (by linarith)]
    nlinarith
  obtain ⟨hu, hl⟩ := theorem_T (d := 2) le_rfl h0 h1 hS
  apply worstTime_eq
  · intro z hz
    obtain ⟨t, h0', h1', h2'⟩ := hu z hz
    exact ⟨t, h0', h1'.le, h2'⟩
  · exact fun T hT => hl T hT

theorem worstTime_two_top {δ : ℝ} (h : 1 / 4 < δ) :
    (∀ c, ¬ UpperBound 2 δ c) ∧ ∃ z : Fin 2 → ℝ, (∀ i, 1 ≤ z i) ∧ ∀ t, ¬ LonelyAt δ z t :=
  ⟨Top.not_upperBound_gt_quarter h, ![2, 3], by intro i; fin_cases i <;> simp,
    Top.no_lonely_gt_quarter h⟩

/-- Consistency with the existing `T_2(1/4) = 3/4`. -/
theorem worstTime_two_quarter : worstTime 2 (1 / 4) = 3 / 4 := by
  rw [worstTime_two_mid (by norm_num) le_rfl]; norm_num

theorem worstTime_two_fifth : worstTime 2 (1 / 5) = 9 / 20 := by
  rw [worstTime_two_low (by norm_num) le_rfl]; unfold R; norm_num

/-- The right limit of `T_2` at `1/5` is `11/20`. -/
theorem worstTime_two_right_limit :
    Tendsto (fun δ => worstTime 2 δ) (𝓝[>] (1 / 5 : ℝ)) (𝓝 (11 / 20)) := by
  have hc : ContinuousAt Hmid (1 / 5 : ℝ) := by
    unfold Hmid
    exact ContinuousAt.div (f := fun δ : ℝ => δ * (2 + δ)) (g := fun δ : ℝ => 1 - δ)
      (by fun_prop) (by fun_prop) (by norm_num)
  have ht : Tendsto Hmid (𝓝[>] (1 / 5 : ℝ)) (𝓝 (Hmid (1 / 5))) :=
    hc.tendsto.mono_left nhdsWithin_le_nhds
  have hv : Hmid (1 / 5 : ℝ) = 11 / 20 := by unfold Hmid; norm_num
  rw [hv] at ht
  refine ht.congr' ?_
  filter_upwards [Ioc_mem_nhdsGT (by norm_num : (1 / 5 : ℝ) < 1 / 4)] with δ hδ
  rw [worstTime_two_mid hδ.1 hδ.2]; rfl

/-- `T_2` jumps at `1/5`: value `9/20`, right limit `11/20 ≠ 9/20`. -/
theorem worstTime_two_jump :
    worstTime 2 (1 / 5) = 9 / 20 ∧
      Tendsto (fun δ => worstTime 2 δ) (𝓝[>] (1 / 5 : ℝ)) (𝓝 (11 / 20)) ∧ (9 / 20 : ℝ) ≠ 11 / 20 :=
  ⟨worstTime_two_fifth, worstTime_two_right_limit, by norm_num⟩

#print axioms worstTime_two_mid
#print axioms worstTime_two_low
#print axioms worstTime_two_top
#print axioms worstTime_two_quarter
#print axioms worstTime_two_jump

end Delta5.WorstTime.Full
