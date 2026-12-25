/-
  New/D/ThmU: WOW_F Theorem U.  For `d ≥ 1`, `0 < δ`, `2dδ < 1`, `δ ≤ (1-δ)(1-2dδ)` (i.e. `δ ≤ δ_U(d)`),
  every `z ∈ [1,∞)^d` has a lonely time in `[δ, δ/(1-2dδ))`, hence `T_d(δ) ≤ 1/(1/δ - 2d)`.
  Measure step (Lemma U1): the bad set of one runner inside `[δ,T)` has measure `< 2δT`.
-/
import LRSpectrumFull.Delta5.New.T2.NonAttain

open LonelyTime MeasureTheory Set

namespace Delta5.New.D.U

open Delta5.WorstTime

/-- Times in `[δ,T)` at which the runner of speed `z` is bad. -/
def Bd (δ z T : ℝ) : Set ℝ := {t | δ ≤ t ∧ t < T ∧ ¬ Good δ (t * z)}

theorem bad_arc {δ z T t : ℝ} (hδ : 0 < δ) (hz : 1 ≤ z) (ht : t ∈ Bd δ z T) :
    ∃ k : ℕ, 1 ≤ k ∧ (k : ℝ) < z * T + δ ∧ ((k : ℝ) - δ) / z < t ∧ t < ((k : ℝ) + δ) / z := by
  obtain ⟨h1, h2, h3⟩ := ht
  have hz0 : 0 < z := by linarith
  obtain ⟨k, hk⟩ := NonAttain.not_good_iff.1 h3
  rw [abs_lt] at hk
  have hu : δ ≤ t * z := by nlinarith
  have hk0 : (0 : ℝ) < k := by linarith [hk.2]
  have hk0' : (0 : ℤ) < k := by exact_mod_cast hk0
  lift k to ℕ using hk0'.le
  refine ⟨k, by exact_mod_cast hk0', ?_, ?_, ?_⟩
  · have : t * z < z * T := by nlinarith
    push_cast at hk; linarith [hk.1]
  · rw [div_lt_iff₀ hz0]; push_cast at hk; linarith [hk.2]
  · rw [lt_div_iff₀ hz0]; push_cast at hk; linarith [hk.1]

theorem arc_vol (δ z : ℝ) (hz : 0 < z) (k : ℕ) :
    volume (Ioo (((k : ℝ) - δ) / z) (((k : ℝ) + δ) / z)) = ENNReal.ofReal (2 * δ / z) := by
  rw [Real.volume_Ioo]; congr 1; ring

theorem sum_arc_vol (δ z : ℝ) (hz : 0 < z) (hδ : 0 < δ) (p : ℕ) :
    ∑ k ∈ Finset.Icc 1 p, volume (Ioo (((k : ℝ) - δ) / z) (((k : ℝ) + δ) / z))
      = ENNReal.ofReal (p * (2 * δ / z)) := by
  have hc : 0 ≤ 2 * δ / z := by positivity
  simp_rw [arc_vol δ z hz]
  rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, ENNReal.ofReal_mul (by positivity)]
  simp

/-- Lemma U1 (measure step). -/
theorem measure_bad {δ z T : ℝ} (hδ : 0 < δ) (hδ2 : δ < 1 / 2) (hz : 1 ≤ z) (hT : 0 < T) :
    ∃ m : ℝ, 0 ≤ m ∧ m < 2 * δ * T ∧ volume (Bd δ z T) ≤ ENNReal.ofReal m := by
  have hz0 : 0 < z := by linarith
  set n : ℕ := ⌈z * T + δ⌉₊ - 1 with hn
  have hx : 0 ≤ z * T + δ := by positivity
  have hkn : ∀ t ∈ Bd δ z T, ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ ((k : ℝ) - δ) / z < t ∧ t < ((k : ℝ) + δ) / z := by
    intro t ht
    obtain ⟨k, hk1, hk2, hk3, hk4⟩ := bad_arc hδ hz ht
    have : k < ⌈z * T + δ⌉₊ := Nat.lt_ceil.2 hk2
    exact ⟨k, hk1, by omega, hk3, hk4⟩
  by_cases hn0 : n = 0
  · refine ⟨0, le_rfl, by positivity, ?_⟩
    have : Bd δ z T = ∅ := by
      ext t
      simp only [mem_empty_iff_false, iff_false]
      intro ht
      obtain ⟨k, hk1, hk2, _⟩ := hkn t ht
      omega
    rw [this]; simp
  obtain ⟨p, hp⟩ : ∃ p, n = p + 1 := ⟨n - 1, by omega⟩
  have hceil : ⌈z * T + δ⌉₊ = n + 1 := by omega
  have hnR : (n : ℝ) < z * T + δ := by
    have h1 := Nat.ceil_lt_add_one hx
    rw [hceil] at h1; push_cast at h1; linarith
  have hpR : (p : ℝ) + 1 = n := by rw [hp]; push_cast; ring
  -- bound B: all n arcs full
  have hB : volume (Bd δ z T) ≤ ENNReal.ofReal (n * (2 * δ / z)) := by
    calc volume (Bd δ z T)
        ≤ volume (⋃ k ∈ Finset.Icc 1 n, Ioo (((k : ℝ) - δ) / z) (((k : ℝ) + δ) / z)) := by
          apply measure_mono
          intro t ht
          obtain ⟨k, hk1, hk2, hk3, hk4⟩ := hkn t ht
          simp only [mem_iUnion]
          exact ⟨k, Finset.mem_Icc.2 ⟨hk1, hk2⟩, hk3, hk4⟩
      _ ≤ ∑ k ∈ Finset.Icc 1 n, volume (Ioo (((k : ℝ) - δ) / z) (((k : ℝ) + δ) / z)) :=
          measure_biUnion_finset_le _ _
      _ = ENNReal.ofReal (n * (2 * δ / z)) := sum_arc_vol δ z hz0 hδ n
  -- bound A: p full arcs and a truncated last arc
  have hlast : 0 ≤ T - ((n : ℝ) - δ) / z := by
    have : ((n : ℝ) - δ) / z ≤ T := by
      rw [div_le_iff₀ hz0]; linarith
    linarith
  have hA : volume (Bd δ z T) ≤ ENNReal.ofReal (p * (2 * δ / z) + (T - ((n : ℝ) - δ) / z)) := by
    calc volume (Bd δ z T)
        ≤ volume ((⋃ k ∈ Finset.Icc 1 p, Ioo (((k : ℝ) - δ) / z) (((k : ℝ) + δ) / z)) ∪
              Ioo (((n : ℝ) - δ) / z) T) := by
          apply measure_mono
          intro t ht
          obtain ⟨k, hk1, hk2, hk3, hk4⟩ := hkn t ht
          by_cases hkp : k ≤ p
          · left
            simp only [mem_iUnion]
            exact ⟨k, Finset.mem_Icc.2 ⟨hk1, hkp⟩, hk3, hk4⟩
          · right
            have : k = n := by omega
            subst this
            exact ⟨hk3, ht.2.1⟩
      _ ≤ volume (⋃ k ∈ Finset.Icc 1 p, Ioo (((k : ℝ) - δ) / z) (((k : ℝ) + δ) / z)) +
            volume (Ioo (((n : ℝ) - δ) / z) T) := measure_union_le _ _
      _ ≤ (∑ k ∈ Finset.Icc 1 p, volume (Ioo (((k : ℝ) - δ) / z) (((k : ℝ) + δ) / z))) +
            volume (Ioo (((n : ℝ) - δ) / z) T) := by
          gcongr; exact measure_biUnion_finset_le _ _
      _ = ENNReal.ofReal (p * (2 * δ / z) + (T - ((n : ℝ) - δ) / z)) := by
          rw [sum_arc_vol δ z hz0 hδ p, Real.volume_Ioo,
            ENNReal.ofReal_add (by positivity) hlast]
  by_cases hc : (n : ℝ) + δ ≤ z * T
  · refine ⟨n * (2 * δ / z), by positivity, ?_, hB⟩
    have : (n : ℝ) * (2 * δ / z) = 2 * δ * n / z := by ring
    rw [this, div_lt_iff₀ hz0]
    nlinarith
  · push Not at hc
    refine ⟨p * (2 * δ / z) + (T - ((n : ℝ) - δ) / z), by positivity, ?_, hA⟩
    have e : (p : ℝ) * (2 * δ / z) + (T - ((n : ℝ) - δ) / z)
        = (2 * δ * p + T * z - n + δ) / z := by field_simp; ring
    rw [e, div_lt_iff₀ hz0]
    nlinarith

theorem upper_U {d : ℕ} (hd : 1 ≤ d) {δ : ℝ} (hδ : 0 < δ) (h2 : 2 * d * δ < 1)
    (hT : δ ≤ (1 - δ) * (1 - 2 * d * δ)) (z : Fin d → ℝ) (hz : ∀ i, 1 ≤ z i) :
    ∃ t, δ ≤ t ∧ t < δ / (1 - 2 * d * δ) ∧ LonelyAt δ z t := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hδ2 : δ < 1 / 2 := by nlinarith
  have hc : 0 < 1 - 2 * d * δ := by linarith
  set Ts := δ / (1 - 2 * d * δ) with hTs
  have hTc : Ts * (1 - 2 * d * δ) = δ := by rw [hTs]; exact div_mul_cancel₀ _ hc.ne'
  have hTs0 : 0 < Ts := by rw [hTs]; positivity
  have hTs1 : Ts ≤ 1 - δ := by
    by_contra h; push Not at h
    have := mul_lt_mul_of_pos_right h hc
    nlinarith
  have hδT : δ < Ts := by nlinarith [mul_pos hTs0 (by positivity : (0:ℝ) < 2 * d * δ)]
  by_contra hno
  push Not at hno
  have hcov : Ico δ Ts ⊆ ⋃ i, Bd δ (z i) Ts := by
    intro t ht
    have hg : Good δ t := good_of_icc 0 (by push_cast; linarith [ht.1]) (by push_cast; linarith [ht.2])
    by_contra hnot
    simp only [mem_iUnion, not_exists] at hnot
    exact hno t ht.1 ht.2 ⟨hg, fun i => by
      by_contra hb
      exact hnot i ⟨ht.1, ht.2, hb⟩⟩
  haveI : NeZero d := ⟨by omega⟩
  choose m hm0 hm1 hm2 using fun i => measure_bad hδ hδ2 (hz i) hTs0
  have h1 : volume (Ico δ Ts) ≤ ENNReal.ofReal (∑ i, m i) := by
    calc volume (Ico δ Ts) ≤ volume (⋃ i, Bd δ (z i) Ts) := measure_mono hcov
      _ ≤ ∑ i, volume (Bd δ (z i) Ts) := measure_iUnion_fintype_le _ _
      _ ≤ ∑ i, ENNReal.ofReal (m i) := Finset.sum_le_sum fun i _ => hm2 i
      _ = ENNReal.ofReal (∑ i, m i) := (ENNReal.ofReal_sum_of_nonneg fun i _ => hm0 i).symm
  rw [Real.volume_Ico] at h1
  have h3 := (ENNReal.ofReal_le_ofReal_iff (Finset.sum_nonneg fun i _ => hm0 i)).1 h1
  have h4 : ∑ i, m i < ∑ _i : Fin d, 2 * δ * Ts :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => hm1 i
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h4
  nlinarith

theorem upperBound_U {d : ℕ} (hd : 1 ≤ d) {δ : ℝ} (hδ : 0 < δ) (h2 : 2 * d * δ < 1)
    (hT : δ ≤ (1 - δ) * (1 - 2 * d * δ)) : UpperBound d δ (δ / (1 - 2 * d * δ)) := by
  intro z hz
  obtain ⟨t, h1, h2', h3⟩ := upper_U hd hδ h2 hT z hz
  exact ⟨t, by linarith, h2'.le, h3⟩

/-- `T_d(δ) ≤ δ/(1-2dδ)` (any `c` with `UpperBound d δ c` bounds the worst time). -/
theorem worstTime_le_U {d : ℕ} (hd : 1 ≤ d) {δ : ℝ} (hδ : 0 < δ) (h2 : 2 * d * δ < 1)
    (hT : δ ≤ (1 - δ) * (1 - 2 * d * δ)) : worstTime d δ ≤ δ / (1 - 2 * d * δ) := by
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨z, rfl⟩
  obtain ⟨t, h0, htc, h⟩ := upperBound_U hd hδ h2 hT z.1 z.2
  exact (firstLonely_le h0 h).trans htc

#print axioms measure_bad
#print axioms upper_U
#print axioms worstTime_le_U

end Delta5.New.D.U
