/-
  New/T2/NonAttain: non-attainment of the worst first lonely time (PERFECT_A, Lemma 3.1).

  If the supremum `T_d(δ)` is attained by some `z ∈ [1,∞)^d`, then it lies in `δ + ℕ`.
  Definitions are those of `Delta5.WorstTime.Defs` (`LonelyAt`, `firstLonely`, `UpperBound`).
-/
import LRSpectrumFull.Delta5.WorstTime.Basic

open LonelyTime Filter Topology Set

namespace Delta5.WorstTime.NonAttain

theorem good_iff {δ u : ℝ} : Good δ u ↔ ∀ n : ℤ, δ ≤ |u - n| := by
  constructor
  · intro h n
    by_contra hc
    push Not at hc
    exact not_good_of_abs n hc h
  · intro h
    exact h (round u)

theorem not_good_iff {δ u : ℝ} : ¬ Good δ u ↔ ∃ n : ℤ, |u - n| < δ := by
  rw [good_iff]; push Not; rfl

theorem good_of_tendsto {δ a : ℝ} {u : ℕ → ℝ} (hu : Tendsto u atTop (𝓝 a))
    (hg : ∀ k, Good δ (u k)) : Good δ a := by
  rw [good_iff]
  intro n
  exact ge_of_tendsto (hu.sub_const (n : ℝ)).abs
    (Eventually.of_forall fun k => good_iff.1 (hg k) n)

theorem isClosed_lonely (δ : ℝ) {d : ℕ} (z : Fin d → ℝ) :
    IsClosed {t : ℝ | 0 ≤ t ∧ LonelyAt δ z t} := by
  have h1 : IsClosed {t : ℝ | 0 ≤ t} := isClosed_le continuous_const continuous_id
  have h2 : IsClosed {t : ℝ | Good δ t} := by
    have : {t : ℝ | Good δ t} = ⋂ n : ℤ, {t : ℝ | δ ≤ |t - n|} := by
      ext t; simp [good_iff]
    rw [this]
    exact isClosed_iInter fun n => isClosed_le continuous_const (by fun_prop)
  have h3 : ∀ i, IsClosed {t : ℝ | Good δ (t * z i)} := fun i => by
    have : {t : ℝ | Good δ (t * z i)} = ⋂ n : ℤ, {t : ℝ | δ ≤ |t * z i - n|} := by
      ext t; simp [good_iff]
    rw [this]
    exact isClosed_iInter fun n => isClosed_le continuous_const (by fun_prop)
  have : {t : ℝ | 0 ≤ t ∧ LonelyAt δ z t} =
      {t : ℝ | 0 ≤ t} ∩ {t : ℝ | Good δ t} ∩ ⋂ i, {t : ℝ | Good δ (t * z i)} := by
    ext t; simp [LonelyAt, and_assoc]
  rw [this]
  exact (h1.inter h2).inter (isClosed_iInter h3)

/-- The first lonely time is itself a lonely time (the lonely set is closed). -/
theorem firstLonely_mem {δ : ℝ} {d : ℕ} {z : Fin d → ℝ}
    (hne : ({t : ℝ | 0 ≤ t ∧ LonelyAt δ z t}).Nonempty) :
    0 ≤ firstLonely δ z ∧ LonelyAt δ z (firstLonely δ z) :=
  (isClosed_lonely δ z).csInf_mem hne ⟨0, fun _ hs => hs.1⟩

theorem eventually_good_left {δ w T : ℝ} (hw : 0 < w) (hg : Good δ (T * w))
    (hne : ∀ m : ℤ, T * w ≠ m + δ) : ∀ᶠ t in 𝓝[<] T, Good δ (t * w) := by
  obtain ⟨n, h1, h2⟩ := icc_of_good hg
  have h1' : (n : ℝ) + δ < T * w := lt_of_le_of_ne h1 (hne n).symm
  have hopen : IsOpen {t : ℝ | (n : ℝ) + δ < t * w} :=
    isOpen_lt continuous_const (continuous_id.mul continuous_const)
  have hm : {t : ℝ | (n : ℝ) + δ < t * w} ∈ 𝓝[<] T :=
    nhdsWithin_le_nhds (hopen.mem_nhds h1')
  filter_upwards [hm, self_mem_nhdsWithin] with t ht hlt
  have : t * w < T * w := mul_lt_mul_of_pos_right hlt hw
  exact good_of_icc n ht.le (by simp only [mem_Iio] at hlt; linarith)

theorem pos_of_lonely {δ T : ℝ} (hδ : 0 < δ) (h0 : 0 ≤ T) (hg : Good δ T) : 0 < T := by
  rcases h0.eq_or_lt with h | h
  · subst h
    exfalso
    have := not_good_of_abs (δ := δ) (u := 0) 0 (by simpa using hδ)
    exact this hg
  · exact h

/-- At the first lonely time some runner (base of speed 1, or one of the `z i`) sits exactly at the
right end `m + δ` of one of its arcs. -/
theorem exists_edge {d : ℕ} {δ : ℝ} (hδ : 0 < δ) {z : Fin d → ℝ} (hz : ∀ i, 1 ≤ z i)
    (hne : ({t : ℝ | 0 ≤ t ∧ LonelyAt δ z t}).Nonempty) :
    (∃ m : ℤ, firstLonely δ z = m + δ) ∨ ∃ i, ∃ m : ℤ, firstLonely δ z * z i = m + δ := by
  by_contra hcon
  push Not at hcon
  obtain ⟨hc1, hc2⟩ := hcon
  obtain ⟨hT0, hTb, hTz⟩ := firstLonely_mem hne
  set T := firstLonely δ z with hT
  have hTpos : 0 < T := pos_of_lonely hδ hT0 hTb
  have e0 : ∀ᶠ t in 𝓝[<] T, Good δ (t * 1) := by
    refine eventually_good_left one_pos (by simpa using hTb) ?_
    intro m; simpa using hc1 m
  have ei : ∀ᶠ t in 𝓝[<] T, ∀ i, Good δ (t * z i) :=
    Filter.eventually_all.2 fun i =>
      eventually_good_left (by linarith [hz i]) (hTz i) (hc2 i)
  have ep : ∀ᶠ t in 𝓝[<] T, t ∈ Ioo 0 T := Ioo_mem_nhdsLT hTpos
  obtain ⟨t, ht0, hti, htp⟩ := (e0.and (ei.and ep)).exists
  have hl : LonelyAt δ z t := ⟨by simpa using ht0, hti⟩
  have := firstLonely_le htp.1.le hl
  linarith [htp.2]

theorem tendsto_eta (c : ℝ) : Tendsto (fun k : ℕ => c / ((k : ℝ) + 1)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)

/-- **Lemma 3.1 (PERFECT_A).** If the worst first lonely time is attained, it lies in `δ + ℕ`. -/
theorem attained_mem {d : ℕ} {δ T : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hub : UpperBound d δ T)
    {z : Fin d → ℝ} (hz : ∀ i, 1 ≤ z i) (hT : firstLonely δ z = T) :
    ∃ n : ℕ, T = n + δ := by
  have hne : ({t : ℝ | 0 ≤ t ∧ LonelyAt δ z t}).Nonempty := by
    obtain ⟨t, h0, _, h⟩ := hub z hz
    exact ⟨t, h0, h⟩
  obtain ⟨hT0, hTb, hTz⟩ := firstLonely_mem hne
  rw [hT] at hT0 hTb hTz
  have hTpos : 0 < T := pos_of_lonely hδ0 hT0 hTb
  have base : ∀ m : ℤ, T = m + δ → ∃ n : ℕ, T = n + δ := by
    intro m hm
    have hm0 : 0 ≤ m := by
      have : (-1 : ℝ) < m := by linarith
      have : (-1 : ℤ) < m := by exact_mod_cast this
      omega
    lift m to ℕ using hm0
    exact ⟨m, by simpa using hm⟩
  rcases exists_edge hδ0 hz hne with ⟨m, hm⟩ | ⟨i, m, hm⟩
  · rw [hT] at hm; exact base m hm
  · rw [hT] at hm
    rcases (hz i).eq_or_lt with h1 | h1
    · rw [← h1] at hm
      exact base m (by simpa using hm)
    · -- perturb runner `i` to the left
      exfalso
      set c : ℝ := 1 - 1 / z i with hc
      have hzi0 : 0 < z i := by linarith
      have hc0 : 0 < c := by
        rw [hc]; have : 1 / z i < 1 := by rw [div_lt_one hzi0]; exact h1
        linarith
      set η : ℕ → ℝ := fun k => c / ((k : ℝ) + 1) with hη
      have hη0 : ∀ k, 0 < η k := fun k => by simp only [hη]; positivity
      have hηc : ∀ k, η k ≤ c := fun k => by
        simp only [hη]
        rw [div_le_iff₀ (by positivity)]
        nlinarith [Nat.cast_nonneg (α := ℝ) k]
      set zk : ℕ → Fin d → ℝ := fun k => Function.update z i (z i * (1 - η k)) with hzk
      have hzk1 : ∀ k j, 1 ≤ zk k j := by
        intro k j
        by_cases hji : j = i
        · subst hji
          simp only [hzk, Function.update_self]
          have : 1 ≤ z j * (1 - c) := by
            have : z j * (1 - c) = 1 := by rw [hc]; field_simp; ring
            linarith
          have : z j * (1 - c) ≤ z j * (1 - η k) :=
            mul_le_mul_of_nonneg_left (by linarith [hηc k]) hzi0.le
          linarith
        · simp only [hzk, Function.update_of_ne hji]; exact hz j
      choose t ht0 htle htl using fun k => hub (zk k) (hzk1 k)
      obtain ⟨a, ha, φ, hφ, hlim⟩ := isCompact_Icc.tendsto_subseq
        (x := t) (fun k => (⟨ht0 k, htle k⟩ : t k ∈ Icc (0 : ℝ) T))
      have hηφ : Tendsto (fun k => η (φ k)) atTop (𝓝 0) :=
        (tendsto_eta c).comp hφ.tendsto_atTop
      have hzj : ∀ j, Tendsto (fun k => zk (φ k) j) atTop (𝓝 (z j)) := by
        intro j
        by_cases hji : j = i
        · subst hji
          simp only [hzk, Function.update_self]
          have := (tendsto_const_nhds (x := z j)).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub hηφ)
          simpa using this
        · simp only [hzk, Function.update_of_ne hji]
          exact tendsto_const_nhds
      have hlon : LonelyAt δ z a := by
        refine ⟨good_of_tendsto hlim fun k => (htl (φ k)).1, fun j => ?_⟩
        exact good_of_tendsto (hlim.mul (hzj j)) fun k => (htl (φ k)).2 j
      have hge : T ≤ a := by
        have := firstLonely_le ha.1 hlon
        rw [hT] at this; exact this
      have haT : a = T := le_antisymm ha.2 hge
      have hlim2 : Tendsto (fun k => t (φ k) * (z i * (1 - η (φ k)))) atTop (𝓝 (T * z i)) := by
        have h1 := hlim.mul (tendsto_const_nhds (x := z i) |>.mul
          ((tendsto_const_nhds (x := (1 : ℝ))).sub hηφ))
        rw [haT] at h1
        simpa using h1
      rw [hm] at hlim2
      obtain ⟨k, hk⟩ := (Metric.tendsto_nhds.1 hlim2 δ hδ0).exists
      have hgood := good_iff.1 ((htl (φ k)).2 i) m
      have hzki : zk (φ k) i = z i * (1 - η (φ k)) := by simp [hzk]
      rw [hzki] at hgood
      rw [Real.dist_eq] at hk
      set u := t (φ k) * (z i * (1 - η (φ k))) with hu
      have hη1 := hη0 (φ k)
      have hmd : 0 < (m : ℝ) + δ := by rw [← hm]; positivity
      have hu1 : u ≤ T * (z i * (1 - η (φ k))) := by
        have : 0 ≤ z i * (1 - η (φ k)) := by
          have := hzk1 (φ k) i
          rw [hzki] at this; linarith
        exact mul_le_mul_of_nonneg_right (htle (φ k)) this
      have hu2 : T * (z i * (1 - η (φ k))) = ((m : ℝ) + δ) * (1 - η (φ k)) := by
        rw [← hm]; ring
      have hu3 : u < (m : ℝ) + δ := by nlinarith
      rw [abs_lt] at hk
      have hu4 : (m : ℝ) < u := by linarith [hk.1]
      rw [abs_of_pos (by linarith : 0 < u - m)] at hgood
      linarith

#print axioms attained_mem

end Delta5.WorstTime.NonAttain
