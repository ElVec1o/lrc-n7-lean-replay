import LRSpectrumFull.Delta5.N7K4.Leaf3

/-!
# N7K4S.CMeas: Lemma C (counted measure bound)

`vol_badT_count`: if `(b - a) v ≤ N` (`N` a natural number) then the bad set of the speed `v` has measure at most
`N * 2δ / v` in `Ioc a b` (from `Meas.vol_blocks`).
`lemC`: speeds `z (k0 + idx)` with integer multiplicities `ns[idx]`; if `A = 2δ Σ ns[idx] / z (k0 + idx)` satisfies
`A * z (k0 + idx) < ns[idx]` for all `idx` (C2) and `A < b - a`, then `[a, b]` contains a time good for all of them.
-/

open CoveringAtInfinity MeasureTheory Set

namespace Delta5.N7K4

theorem vol_badT_count {δ v : ℝ} (hδ0 : 0 < δ) (hδ1 : 2 * δ < 1) (hv : 0 < v) {a b : ℝ} (hab : a ≤ b)
    (N : ℕ) (hN : (b - a) * v ≤ N) :
    volume (BadT δ v ∩ Ioc a b) ≤ ENNReal.ofReal ((N : ℝ) * (2 * δ) / v) := by
  have hpre : BadT δ v ∩ Ioc a b = (fun t => t * v) ⁻¹' (Bad δ ∩ Ioc (a * v) (b * v)) := by
    ext t
    simp only [BadT, Bad, mem_inter_iff, mem_setOf_eq, mem_preimage, mem_Ioc]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, mul_lt_mul_of_pos_right h2 hv, mul_le_mul_of_nonneg_right h3 hv.le⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, lt_of_mul_lt_mul_right h2 hv.le, le_of_mul_le_mul_right h3 hv⟩
  rw [hpre, Real.volume_preimage_mul_right hv.ne']
  set y : ℝ := b * v - a * v with hy
  have hy0 : 0 ≤ y := by rw [hy]; nlinarith
  have hyN : y ≤ N := by rw [hy]; nlinarith
  set n : ℕ := ⌊y⌋₊ with hn
  have hn1 : (n : ℝ) ≤ y := Nat.floor_le hy0
  have hn2 : y < n + 1 := Nat.lt_floor_add_one y
  have hy1 : y - n < 1 := by linarith
  have hy2 : 0 ≤ y - n := by linarith
  have hblocks := vol_blocks hδ0 hδ1 n (a * v) (y - n) hy2 hy1
  have hsub : Bad δ ∩ Ioc (a * v) (b * v) = Bad δ ∩ Ioc (a * v) (a * v + n + (y - n)) := by
    congr 2; rw [hy]; ring
  rw [hsub]
  have hinv : |v⁻¹| = v⁻¹ := abs_of_pos (inv_pos.mpr hv)
  rw [hinv]
  have key : (n : ℝ) * (2 * δ) + min (y - n) (2 * δ) ≤ (N : ℝ) * (2 * δ) := by
    rcases lt_or_ge n N with h | h
    · have h1 : (n : ℝ) + 1 ≤ N := by exact_mod_cast h
      have := min_le_right (y - n) (2 * δ)
      nlinarith
    · have h1 : (N : ℝ) ≤ n := by exact_mod_cast h
      have h2 : y - n ≤ 0 := by linarith
      have h3 : min (y - n) (2 * δ) ≤ 0 := le_trans (min_le_left _ _) h2
      have h4 : (n : ℝ) * (2 * δ) ≤ (N : ℝ) * (2 * δ) := by
        have : (n : ℝ) = N := le_antisymm (by linarith) h1
        rw [this]
      linarith
  calc ENNReal.ofReal v⁻¹ * volume (Bad δ ∩ Ioc (a * v) (a * v + n + (y - n)))
      ≤ ENNReal.ofReal v⁻¹ * ENNReal.ofReal ((n : ℝ) * (2 * δ) + min (y - n) (2 * δ)) :=
        mul_le_mul_right hblocks _
    _ = ENNReal.ofReal (v⁻¹ * ((n : ℝ) * (2 * δ) + min (y - n) (2 * δ))) := by
        rw [ENNReal.ofReal_mul (inv_pos.mpr hv).le]
    _ ≤ ENNReal.ofReal ((N : ℝ) * (2 * δ) / v) := by
        apply ENNReal.ofReal_le_ofReal
        rw [div_eq_inv_mul]
        exact mul_le_mul_of_nonneg_left key (inv_pos.mpr hv).le

theorem wsR_eq_sum (z : ℕ → ℝ) : ∀ (ns : List ℕ) (k0 : ℕ),
    wsR z k0 ns = ∑ i ∈ Finset.range ns.length, (lgetN ns i : ℝ) / z (k0 + i) := by
  intro ns
  induction ns with
  | nil => intro k0; simp [wsR]
  | cons w W ih =>
    intro k0
    simp only [wsR, List.length_cons]
    rw [Finset.sum_range_succ', ih (k0 + 1)]
    have : ∀ i, (lgetN (w :: W) (i + 1) : ℝ) / z (k0 + (i + 1)) = (lgetN W i : ℝ) / z (k0 + 1 + i) := by
      intro i
      simp only [lgetN]
      rw [show k0 + (i + 1) = k0 + 1 + i by ring]
    simp only [this]
    simp only [lgetN, add_zero]
    ring

/-- the measure bound by the multiplicities of a list: runner `idx` is `z (k0 + idx)`, weight `lgetN ns idx` -/
theorem lemC {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : 2 * δ < 1) (z : ℕ → ℝ) (ns : List ℕ) (k0 : ℕ)
    (hz : ∀ k, k0 ≤ k → k < k0 + ns.length → 0 < z k)
    (hC2 : ∀ idx, idx < ns.length → 2 * δ * wsR z k0 ns * z (k0 + idx) < (lgetN ns idx : ℝ))
    (a b : ℝ) (hab : a ≤ b) (h : 2 * δ * wsR z k0 ns < b - a) :
    ∃ t, a ≤ t ∧ t ≤ b ∧ ∀ k, k0 ≤ k → k < k0 + ns.length → Gd δ (t * z k) := by
  set A : ℝ := 2 * δ * wsR z k0 ns with hA
  rcases Nat.eq_zero_or_pos ns.length with h0 | hpos
  · exact ⟨a, le_refl _, hab, fun k h1 h2 => by omega⟩
  -- the smallest ratio
  have hne : (Finset.range ns.length).Nonempty := ⟨0, by simp [hpos]⟩
  obtain ⟨i0, hi0, himin⟩ := Finset.exists_min_image (Finset.range ns.length)
    (fun idx => (lgetN ns idx : ℝ) / z (k0 + idx)) hne
  have hi0' := Finset.mem_range.mp hi0
  have hz0 : 0 < z (k0 + i0) := hz _ (by omega) (by omega)
  set ρ : ℝ := (lgetN ns i0 : ℝ) / z (k0 + i0) with hρ
  have hAρ : A < ρ := by
    rw [hρ, lt_div_iff₀ hz0]; exact hC2 i0 hi0'
  set ℓ : ℝ := min (b - a) ρ with hℓ
  have hA0 : 0 ≤ A := by
    rw [hA, wsR_eq_sum]
    apply mul_nonneg (by positivity)
    apply Finset.sum_nonneg
    intro i hi
    have hi' := Finset.mem_range.mp hi
    have := hz (k0 + i) (by omega) (by omega)
    positivity
  have hℓA : A < ℓ := lt_min h hAρ
  have hℓ0 : 0 ≤ ℓ := by linarith
  have hℓab : ℓ ≤ b - a := min_le_left _ _
  have hℓρ : ℓ ≤ ρ := min_le_right _ _
  by_contra hcon
  push Not at hcon
  have hcov : Ioc a (a + ℓ) ⊆ ⋃ i ∈ Finset.range ns.length, (BadT δ (z (k0 + i)) ∩ Ioc a (a + ℓ)) := by
    intro t ht
    obtain ⟨k, hk1, hk2, hk3⟩ := hcon t ht.1.le (by linarith [ht.2]) 
    simp only [mem_iUnion, Finset.mem_range]
    refine ⟨k - k0, by omega, ?_, ht⟩
    have : k0 + (k - k0) = k := by omega
    rw [this]
    show nd (t * z k) < δ
    exact not_le.mp hk3
  have hbound : ∀ i ∈ Finset.range ns.length,
      volume (BadT δ (z (k0 + i)) ∩ Ioc a (a + ℓ)) ≤ ENNReal.ofReal (2 * δ * ((lgetN ns i : ℝ) / z (k0 + i))) := by
    intro i hi
    have hi' := Finset.mem_range.mp hi
    have hzi : 0 < z (k0 + i) := hz _ (by omega) (by omega)
    have hmin := himin i hi
    have hle : (a + ℓ - a) * z (k0 + i) ≤ (lgetN ns i : ℕ) := by
      have : ℓ ≤ (lgetN ns i : ℝ) / z (k0 + i) := le_trans hℓρ hmin
      rw [le_div_iff₀ hzi] at this
      linarith
    have := vol_badT_count hδ0 hδ1 hzi (a := a) (b := a + ℓ) (by linarith) (lgetN ns i) hle
    calc _ ≤ _ := this
      _ = _ := by congr 1; ring
  have h1 : ENNReal.ofReal ℓ ≤ ∑ i ∈ Finset.range ns.length, ENNReal.ofReal (2 * δ * ((lgetN ns i : ℝ) / z (k0 + i))) := by
    calc ENNReal.ofReal ℓ = volume (Ioc a (a + ℓ)) := by rw [Real.volume_Ioc]; congr 1; ring
      _ ≤ volume (⋃ i ∈ Finset.range ns.length, (BadT δ (z (k0 + i)) ∩ Ioc a (a + ℓ))) := measure_mono hcov
      _ ≤ ∑ i ∈ Finset.range ns.length, volume (BadT δ (z (k0 + i)) ∩ Ioc a (a + ℓ)) := measure_biUnion_finset_le _ _
      _ ≤ _ := Finset.sum_le_sum hbound
  have hnn : ∀ i ∈ Finset.range ns.length, 0 ≤ 2 * δ * ((lgetN ns i : ℝ) / z (k0 + i)) := by
    intro i hi
    have hi' := Finset.mem_range.mp hi
    have := hz (k0 + i) (by omega) (by omega)
    positivity
  rw [← ENNReal.ofReal_sum_of_nonneg hnn] at h1
  have hs : 0 ≤ ∑ i ∈ Finset.range ns.length, 2 * δ * ((lgetN ns i : ℝ) / z (k0 + i)) := Finset.sum_nonneg hnn
  have h2 := (ENNReal.ofReal_le_ofReal_iff hs).mp h1
  have e : ∑ i ∈ Finset.range ns.length, 2 * δ * ((lgetN ns i : ℝ) / z (k0 + i)) = A := by
    rw [hA, ← Finset.mul_sum]
    congr 1
    exact (wsR_eq_sum z ns k0).symm
  rw [e] at h2
  linarith

end Delta5.N7K4
