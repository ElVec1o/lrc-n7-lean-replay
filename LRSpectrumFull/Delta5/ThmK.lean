import LRSpectrumFull.CoveringAtInfinity

/-!
# Theorem K (peak killing), part 1: the one-round level `F_N`, attainment, strictness

Source: `general_law/OPUS_ADVANCE.md` section 2, `paper2.tex` Theorem K.

`F_N(z) = max_{t ∈ [0,N]} min(‖t‖, minᵢ ‖t zᵢ‖)`, written max-free as
`FN N z = sSup {l ≥ 0 | ∃ t ∈ [0,N], l ≤ ‖t‖ ∧ ∀ i, l ≤ ‖t zᵢ‖}`.
-/

open CoveringAtInfinity Set Filter Topology

namespace Delta5

/-! ## Facts on `nd` -/

lemma nd_nonneg (y : ℝ) : 0 ≤ nd y := abs_nonneg _

lemma nd_le_half (y : ℝ) : nd y ≤ 1 / 2 := by
  unfold nd; exact abs_sub_round y

lemma nd_le_abs_sub (y : ℝ) (k : ℤ) : nd y ≤ |y - k| := by
  unfold nd; exact round_le y k

lemma nd_lip (x y : ℝ) : |nd x - nd y| ≤ |x - y| := by
  have h1 : nd (y - x) ≤ |y - x| := by simpa using nd_le_abs_sub (y - x) 0
  have h2 : nd (x - y) ≤ |x - y| := by simpa using nd_le_abs_sub (x - y) 0
  have a := nd_le_add y x
  have b := nd_le_add x y
  rw [abs_sub_comm y x] at h1
  rw [abs_le]; constructor <;> linarith

lemma nd_continuous : Continuous nd := by
  have : LipschitzWith 1 nd := LipschitzWith.of_dist_le_mul (fun x y => by
    simpa [Real.dist_eq] using nd_lip x y)
  exact this.continuous

lemma nd_zero : nd 0 = 0 := by simp [nd]

lemma nd_natCast (n : ℕ) : nd (n : ℝ) = 0 := by
  have := nd_le_abs_sub (n : ℝ) (n : ℤ)
  have h0 := nd_nonneg (n : ℝ)
  simp at this; linarith

lemma nd_eq_abs {y : ℝ} {n : ℤ} (h : |y - n| < 1 / 2) : nd y = |y - n| := by
  by_cases hm : round y = n
  · unfold nd; rw [hm]
  · exfalso
    have h1 : (1 : ℤ) ≤ |round y - n| := Int.one_le_abs (sub_ne_zero.2 hm)
    have h2 : (1 : ℝ) ≤ |((round y : ℤ) : ℝ) - n| := by
      have := (Int.cast_le (R := ℝ)).2 h1
      simpa using this
    have h3 : |y - (round y : ℤ)| ≤ 1 / 2 := abs_sub_round y
    have h4 : |((round y : ℤ) : ℝ) - n| ≤ |y - (round y : ℤ)| + |y - n| := by
      have := abs_sub_le (round y : ℝ) y (n : ℝ)
      rw [abs_sub_comm (round y : ℝ) y] at this
      exact this
    linarith

/-! ## The level `F_N` -/

/-- `l ≤ ‖t‖` and `l ≤ ‖t zᵢ‖` for all `i`. -/
def Good {d : ℕ} (l : ℝ) (z : Fin d → ℝ) (t : ℝ) : Prop :=
  l ≤ nd t ∧ ∀ i, l ≤ nd (t * z i)

/-- Attainable levels in the first `N` rounds. -/
def SF (N : ℕ) {d : ℕ} (z : Fin d → ℝ) : Set ℝ :=
  {l | 0 ≤ l ∧ ∃ t ∈ Icc (0 : ℝ) N, Good l z t}

/-- `F_N(z) = max_{t ∈ [0,N]} min(‖t‖, minᵢ ‖t zᵢ‖)`. -/
noncomputable def FN (N : ℕ) {d : ℕ} (z : Fin d → ℝ) : ℝ := sSup (SF N z)

lemma SF_zero (N : ℕ) {d : ℕ} (z : Fin d → ℝ) : (0 : ℝ) ∈ SF N z :=
  ⟨le_refl _, 0, ⟨le_refl _, by positivity⟩, nd_nonneg _, fun i => nd_nonneg _⟩

lemma SF_bdd (N : ℕ) {d : ℕ} (z : Fin d → ℝ) : BddAbove (SF N z) := by
  refine ⟨1 / 2, ?_⟩
  rintro l ⟨_, t, _, h1, _⟩
  exact le_trans h1 (nd_le_half t)

lemma SF_compact (N : ℕ) {d : ℕ} (z : Fin d → ℝ) : IsCompact (SF N z) := by
  set A : Set (ℝ × ℝ) := {p | p.2 ∈ Icc (0 : ℝ) N ∧ 0 ≤ p.1 ∧ Good p.1 z p.2} with hA
  have hcl : IsClosed A := by
    have e : A = {p : ℝ × ℝ | 0 ≤ p.2} ∩ {p | p.2 ≤ N} ∩ {p | 0 ≤ p.1} ∩ {p | p.1 ≤ nd p.2}
        ∩ ⋂ i, {p | p.1 ≤ nd (p.2 * z i)} := by
      ext p; simp [hA, Good, and_assoc, Set.mem_iInter]
    rw [e]
    refine IsClosed.inter (IsClosed.inter (IsClosed.inter (IsClosed.inter ?_ ?_) ?_) ?_) ?_
    · exact isClosed_le continuous_const continuous_snd
    · exact isClosed_le continuous_snd continuous_const
    · exact isClosed_le continuous_const continuous_fst
    · exact isClosed_le continuous_fst (nd_continuous.comp continuous_snd)
    · exact isClosed_iInter fun i => isClosed_le continuous_fst
        (nd_continuous.comp (continuous_snd.mul continuous_const))
  have hsub : A ⊆ Icc (0 : ℝ) (1 / 2) ×ˢ Icc (0 : ℝ) N := by
    rintro ⟨l, t⟩ ⟨ht, hl, h1, _⟩
    exact ⟨⟨hl, le_trans h1 (nd_le_half t)⟩, ht⟩
  have hc : IsCompact A := (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hcl hsub
  have : SF N z = Prod.fst '' A := by
    ext l; constructor
    · rintro ⟨hl, t, ht, hg⟩; exact ⟨(l, t), ⟨ht, hl, hg⟩, rfl⟩
    · rintro ⟨⟨l', t⟩, ⟨ht, hl, hg⟩, rfl⟩; exact ⟨hl, t, ht, hg⟩
  rw [this]
  exact hc.image continuous_fst

lemma FN_mem (N : ℕ) {d : ℕ} (z : Fin d → ℝ) : FN N z ∈ SF N z :=
  (SF_compact N z).sSup_mem ⟨0, SF_zero N z⟩

lemma le_FN {N : ℕ} {d : ℕ} {z : Fin d → ℝ} {l : ℝ} (h : l ∈ SF N z) : l ≤ FN N z :=
  le_csSup (SF_bdd N z) h

lemma FN_nonneg (N : ℕ) {d : ℕ} (z : Fin d → ℝ) : 0 ≤ FN N z := (FN_mem N z).1

lemma FN_le_half (N : ℕ) {d : ℕ} (z : Fin d → ℝ) : FN N z ≤ 1 / 2 := by
  obtain ⟨_, t, _, h1, _⟩ := FN_mem N z
  exact le_trans h1 (nd_le_half t)

/-- Appending a runner `x`: the tuple `(z, x)`. -/
def app {d : ℕ} (z : Fin d → ℝ) (x : ℝ) : Fin (d + 1) → ℝ := Fin.snoc (α := fun _ => ℝ) z x

lemma good_app {d : ℕ} {l : ℝ} {z : Fin d → ℝ} {x t : ℝ} :
    Good l (app z x) t ↔ Good l z t ∧ l ≤ nd (t * x) := by
  unfold Good app
  rw [Fin.forall_fin_succ']
  simp [and_assoc]

lemma FN_app_le (N : ℕ) {d : ℕ} (z : Fin d → ℝ) (x : ℝ) : FN N (app z x) ≤ FN N z := by
  obtain ⟨h0, t, ht, hg⟩ := FN_mem N (app z x)
  exact le_FN ⟨h0, t, ht, (good_app.1 hg).1⟩

/-- Core of Theorem K: if every maximiser `t` of `g_z` on `[0,N]` has `‖t x‖ < F_N(z)`,
then `F_N(z, x) < F_N(z)`. -/
theorem FN_app_lt (N : ℕ) {d : ℕ} (z : Fin d → ℝ) (x : ℝ)
    (hx : ∀ t ∈ Icc (0 : ℝ) N, Good (FN N z) z t → nd (t * x) < FN N z) :
    FN N (app z x) < FN N z := by
  refine lt_of_le_of_ne (FN_app_le N z x) ?_
  intro heq
  obtain ⟨h0, t, ht, hg⟩ := FN_mem N (app z x)
  have hg' := good_app.1 hg
  rw [heq] at hg'
  have := hx t ht hg'.1
  have := hg'.2
  linarith


/-! ## Part 2: the maximisers are finitely many (needs `0 < F < 1/2`) -/

/-- Local classification of one runner at a time `t0` with `F ≤ ‖t0 v‖`, `0 < F < 1/2`. -/
lemma local_type {v t0 F : ℝ} (hv : 0 < v) (hF0 : 0 < F) (hF1 : F < 1 / 2)
    (h : F ≤ nd (t0 * v)) :
    (F < nd (t0 * v) ∧ ∀ᶠ t in 𝓝 t0, F < nd (t * v)) ∨
    (nd (t0 * v) = F ∧ (∀ᶠ t in 𝓝[<] t0, nd (t * v) < F) ∧ (∀ᶠ t in 𝓝[>] t0, F < nd (t * v))) ∨
    (nd (t0 * v) = F ∧ (∀ᶠ t in 𝓝[<] t0, F < nd (t * v)) ∧ (∀ᶠ t in 𝓝[>] t0, nd (t * v) < F)) := by
  have hc : ContinuousAt (fun t => nd (t * v)) t0 :=
    (nd_continuous.comp (continuous_id.mul continuous_const)).continuousAt
  rcases h.lt_or_eq with hlt | heq
  · left
    exact ⟨hlt, hc.tendsto.eventually (eventually_gt_nhds hlt)⟩
  · right
    have heq' : nd (t0 * v) = F := heq.symm
    set n : ℤ := round (t0 * v) with hn
    have habs : |t0 * v - n| = F := by rw [← heq']; rfl
    -- near t0 we have |t v - n| < 1/2, hence nd (t v) = |t v - n|
    have hcn : ContinuousAt (fun t : ℝ => |t * v - n|) t0 := by fun_prop
    have hE : ∀ᶠ t in 𝓝 t0, |t * v - n| < 1 / 2 :=
      hcn.tendsto.eventually (eventually_lt_nhds (by rw [habs]; exact hF1))
    have hE' : ∀ᶠ t in 𝓝 t0, nd (t * v) = |t * v - n| := hE.mono fun t ht => nd_eq_abs ht
    have hFv : 0 < F / v := by positivity
    have hmul : ∀ a : ℝ, 0 < a → a < F / v → a * v < F := fun a ha h => by
      rwa [lt_div_iff₀ hv] at h
    rcases abs_eq (le_of_lt hF0) |>.1 habs with hr | hf
    · -- rising: t0 v - n = F
      left
      refine ⟨heq', ?_, ?_⟩
      · filter_upwards [nhdsWithin_le_nhds hE', Ioo_mem_nhdsLT (show t0 - F / v < t0 by linarith)]
          with t h1 h2
        rw [h1]
        have a := hmul (t0 - t) (by linarith [h2.2]) (by linarith [h2.1])
        have b : t * v - n = F - (t0 - t) * v := by linarith
        have c : 0 < (t0 - t) * v := mul_pos (by linarith [h2.2]) hv
        rw [b]; exact abs_lt.2 ⟨by linarith, by linarith⟩
      · filter_upwards [nhdsWithin_le_nhds hE', Ioo_mem_nhdsGT (show t0 < t0 + F / v by linarith)]
          with t h1 h2
        rw [h1]
        have c : 0 < (t - t0) * v := mul_pos (by linarith [h2.1]) hv
        have b : t * v - n = F + (t - t0) * v := by linarith
        exact lt_abs.2 (Or.inl (by linarith))
    · right
      refine ⟨heq', ?_, ?_⟩
      · filter_upwards [nhdsWithin_le_nhds hE', Ioo_mem_nhdsLT (show t0 - F / v < t0 by linarith)]
          with t h1 h2
        rw [h1]
        have c : 0 < (t0 - t) * v := mul_pos (by linarith [h2.2]) hv
        have b : t * v - n = -F - (t0 - t) * v := by linarith
        exact lt_abs.2 (Or.inr (by linarith))
      · filter_upwards [nhdsWithin_le_nhds hE', Ioo_mem_nhdsGT (show t0 < t0 + F / v by linarith)]
          with t h1 h2
        rw [h1]
        have a := hmul (t - t0) (by linarith [h2.1]) (by linarith [h2.2])
        have c : 0 < (t - t0) * v := mul_pos (by linarith [h2.1]) hv
        have b : t * v - n = -F + (t - t0) * v := by linarith
        exact abs_lt.2 ⟨by linarith, by linarith⟩

/-- Isolation of a maximiser: a family of positive speeds, `F` the max level on `[0,N]`. -/
lemma max_isolated {ι : Type*} [Fintype ι] (v : ι → ℝ) (hv : ∀ j, 0 < v j) {F N t0 : ℝ}
    (hF0 : 0 < F) (hF1 : F < 1 / 2)
    (hmax : ∀ t ∈ Icc (0 : ℝ) N, ∃ j, nd (t * v j) ≤ F)
    (ht0 : t0 ∈ Ioo (0 : ℝ) N) (hg : ∀ j, F ≤ nd (t0 * v j)) :
    ∀ᶠ t in 𝓝[≠] t0, ¬ ∀ j, F ≤ nd (t * v j) := by
  have cls := fun j => local_type (hv j) hF0 hF1 (hg j)
  -- a rising runner exists
  have hrise : ∃ j, (∀ᶠ t in 𝓝[<] t0, nd (t * v j) < F) := by
    by_contra hno
    have hno := fun j => not_exists.1 hno j
    have hall : ∀ j, ∀ᶠ t in 𝓝[<] t0, F < nd (t * v j) := by
      intro j
      rcases cls j with ⟨_, h⟩ | ⟨_, h1, _⟩ | ⟨_, h1, _⟩
      · exact nhdsWithin_le_nhds h
      · exact absurd h1 (hno j)
      · exact h1
    have h2 := Filter.eventually_all.2 hall
    obtain ⟨t, h3, h4⟩ := (h2.and (Ioo_mem_nhdsLT ht0.1)).exists
    obtain ⟨j, hj⟩ := hmax t ⟨h4.1.le, by linarith [h4.2, ht0.2]⟩
    exact absurd (h3 j) (not_lt.2 hj)
  have hfall : ∃ j, (∀ᶠ t in 𝓝[>] t0, nd (t * v j) < F) := by
    by_contra hno
    have hno := fun j => not_exists.1 hno j
    have hall : ∀ j, ∀ᶠ t in 𝓝[>] t0, F < nd (t * v j) := by
      intro j
      rcases cls j with ⟨_, h⟩ | ⟨_, _, h2⟩ | ⟨_, _, h2⟩
      · exact nhdsWithin_le_nhds h
      · exact h2
      · exact absurd h2 (hno j)
    have h2 := Filter.eventually_all.2 hall
    obtain ⟨t, h3, h4⟩ := (h2.and (Ioo_mem_nhdsGT ht0.2)).exists
    obtain ⟨j, hj⟩ := hmax t ⟨by linarith [h4.1, ht0.1], h4.2.le⟩
    exact absurd (h3 j) (not_lt.2 hj)
  obtain ⟨jr, hr⟩ := hrise
  obtain ⟨jf, hf⟩ := hfall
  have hne : 𝓝[≠] t0 = 𝓝[<] t0 ⊔ 𝓝[>] t0 := by
    rw [← nhdsWithin_union]; congr 1; ext x
    simp only [mem_compl_iff, mem_singleton_iff, mem_union, mem_Iio, mem_Ioi]
    constructor
    · intro h; exact lt_or_gt_of_ne h
    · rintro (h | h)
      · exact h.ne
      · exact h.ne'
  rw [hne, eventually_sup]
  constructor
  · filter_upwards [hr] with t ht hall
    exact absurd (hall jr) (not_le.2 ht)
  · filter_upwards [hf] with t ht hall
    exact absurd (hall jf) (not_le.2 ht)

/-- Positive speeds: the base runner (speed `1`) together with `z`. -/
def spd {d : ℕ} (z : Fin d → ℝ) : Fin (d + 1) → ℝ := Fin.cons 1 z

lemma good_iff_spd {d : ℕ} {l : ℝ} {z : Fin d → ℝ} {t : ℝ} :
    Good l z t ↔ ∀ j, l ≤ nd (t * spd z j) := by
  unfold Good spd
  rw [Fin.forall_fin_succ]
  simp

lemma spd_pos {d : ℕ} {z : Fin d → ℝ} (hz : ∀ i, 1 ≤ z i) (j : Fin (d + 1)) : 0 < spd z j := by
  unfold spd
  refine Fin.cases ?_ (fun i => ?_) j
  · simp
  · simp; linarith [hz i]

lemma nd_of_lt {y : ℝ} (h0 : 0 ≤ y) (h1 : y < 1 / 2) : nd y = y := by
  have := nd_eq_abs (y := y) (n := 0) (by simpa [abs_of_nonneg h0] using h1)
  simpa [abs_of_nonneg h0] using this

/-- `F_N(z) > 0` for positive speeds, `N ≥ 1`. -/
lemma FN_pos {N d : ℕ} (hN : 1 ≤ N) {z : Fin d → ℝ} (hz : ∀ i, 1 ≤ z i) : 0 < FN N z := by
  set S : ℝ := ∑ i, z i with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg (fun i _ => by linarith [hz i])
  have h1 : 0 < 2 + S := by linarith
  set t : ℝ := 1 / (2 * (2 + S)) with ht
  have ht0 : 0 < t := by positivity
  have ht1 : t < 1 / 2 := by
    rw [ht, div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hzS : ∀ i, z i ≤ S := fun i =>
    Finset.single_le_sum (f := z) (fun j _ => by linarith [hz j]) (Finset.mem_univ i)
  have hmem : t ∈ SF N z := by
    refine ⟨ht0.le, t, ⟨ht0.le, ?_⟩, ?_, fun i => ?_⟩
    · have : (1 : ℝ) ≤ N := by exact_mod_cast hN
      linarith
    · rw [nd_of_lt ht0.le ht1]
    · have hlt : t * z i < 1 / 2 := by
        have : t * z i ≤ t * S := mul_le_mul_of_nonneg_left (hzS i) ht0.le
        have e : t * (2 + S) = 1 / 2 := by rw [ht]; field_simp
        nlinarith
      rw [nd_of_lt (by nlinarith [hz i]) hlt]
      nlinarith [hz i]
  exact lt_of_lt_of_le ht0 (le_FN hmem)

/-- The maximisers of `g_z` on `[0,N]`. -/
def Maxers (N : ℕ) {d : ℕ} (z : Fin d → ℝ) : Set ℝ :=
  {t | t ∈ Icc (0 : ℝ) N ∧ Good (FN N z) z t}

lemma hmax_spd {N d : ℕ} (z : Fin d → ℝ) :
    ∀ t ∈ Icc (0 : ℝ) N, ∃ j, nd (t * spd z j) ≤ FN N z := by
  intro t ht
  by_contra hno
  have hno := fun j => not_exists.1 hno j
  obtain ⟨j0, hj0⟩ := Finite.exists_min (fun j : Fin (d + 1) => nd (t * spd z j))
  have hlt : FN N z < nd (t * spd z j0) := not_le.1 (hno j0)
  have hmem : nd (t * spd z j0) ∈ SF N z :=
    ⟨nd_nonneg _, t, ht, good_iff_spd.2 fun j => hj0 j⟩
  exact absurd (le_FN hmem) (not_le.2 hlt)

lemma maxers_closed (N : ℕ) {d : ℕ} (z : Fin d → ℝ) : IsClosed (Maxers N z) := by
  have e : Maxers N z = {t : ℝ | 0 ≤ t} ∩ {t | t ≤ N} ∩ {t | FN N z ≤ nd t}
      ∩ ⋂ i, {t | FN N z ≤ nd (t * z i)} := by
    ext t; simp [Maxers, Good, and_assoc, Set.mem_iInter]
  rw [e]
  refine IsClosed.inter (IsClosed.inter (IsClosed.inter ?_ ?_) ?_) ?_
  · exact isClosed_le continuous_const continuous_id
  · exact isClosed_le continuous_id continuous_const
  · exact isClosed_le continuous_const nd_continuous
  · exact isClosed_iInter fun i => isClosed_le continuous_const
      (nd_continuous.comp (continuous_id.mul continuous_const))

/-- The maximisers are finitely many (`0 < F < 1/2`; the paper's Lemma `cand`). -/
theorem maxers_finite {N d : ℕ} (hN : 1 ≤ N) {z : Fin d → ℝ} (hz : ∀ i, 1 ≤ z i)
    (hF1 : FN N z < 1 / 2) : (Maxers N z).Finite := by
  have hF0 := FN_pos hN hz
  have hcomp : IsCompact (Maxers N z) :=
    isCompact_Icc.of_isClosed_subset (maxers_closed N z) (fun t ht => ht.1)
  have hdisc : IsDiscrete (Maxers N z) := by
    rw [isDiscrete_iff_nhdsNE]
    intro t0 ht0
    rw [Filter.inf_principal_eq_bot]
    obtain ⟨⟨h0, hN'⟩, hg⟩ := ht0
    have hnd0 : nd t0 ≠ 0 := by have := hg.1; intro h; linarith
    have hpos : 0 < t0 := lt_of_le_of_ne h0 (fun h => hnd0 (by rw [← h]; exact nd_zero))
    have hlt : t0 < N := lt_of_le_of_ne hN' (fun h => hnd0 (by rw [h]; exact nd_natCast N))
    have hiso := max_isolated (spd z) (spd_pos hz) (N := N) hF0 hF1 (hmax_spd z)
      ⟨hpos, hlt⟩ (good_iff_spd.1 hg)
    filter_upwards [hiso] with t ht
    intro hmem
    exact ht (good_iff_spd.1 hmem.2)
  exact hcomp.finite hdisc

/-- Arbitrarily large simultaneous small multiples (pigeonhole). -/
lemma exists_large_bohr {s : Set ℝ} (hs : s.Finite) {ε : ℝ} (hε : 0 < ε) (R : ℕ) :
    ∃ x : ℕ, R < x ∧ ∀ t ∈ s, nd ((x : ℝ) * t) < ε := by
  obtain ⟨Q, hQ⟩ := exists_nat_gt (1 / ε)
  have hQ0 : (0 : ℝ) < Q := lt_trans (by positivity) hQ
  have hQpos : 0 < Q := by exact_mod_cast hQ0
  haveI : Finite s := hs.to_subtype
  let f : ℕ → (s → Fin Q) := fun n t =>
    ⟨⌊Int.fract ((n : ℝ) * t.1) * Q⌋₊, by
      rw [Nat.floor_lt (mul_nonneg (Int.fract_nonneg _) hQ0.le)]
      exact mul_lt_of_lt_one_left hQ0 (Int.fract_lt_one _)⟩
  obtain ⟨y, hy⟩ := Finite.exists_infinite_fiber f
  have hinf : (f ⁻¹' {y}).Infinite := Set.infinite_coe_iff.1 hy
  obtain ⟨n1, hn1⟩ := hinf.nonempty
  obtain ⟨n2, hn2, hlt⟩ := hinf.exists_gt (n1 + R)
  refine ⟨n2 - n1, by omega, fun t ht => ?_⟩
  have e1 : f n1 ⟨t, ht⟩ = f n2 ⟨t, ht⟩ := by
    have a : f n1 = y := hn1
    have b : f n2 = y := hn2
    rw [a, b]
  have e2 : ⌊Int.fract ((n1 : ℝ) * t) * Q⌋₊ = ⌊Int.fract ((n2 : ℝ) * t) * Q⌋₊ :=
    congrArg Fin.val e1
  set a := Int.fract ((n1 : ℝ) * t) * Q with ha
  set b := Int.fract ((n2 : ℝ) * t) * Q with hb
  have ha0 : 0 ≤ a := mul_nonneg (Int.fract_nonneg _) hQ0.le
  have hb0 : 0 ≤ b := mul_nonneg (Int.fract_nonneg _) hQ0.le
  have h1 := Nat.floor_le ha0
  have h2 := Nat.lt_floor_add_one a
  have h3 := Nat.floor_le hb0
  have h4 := Nat.lt_floor_add_one b
  rw [e2] at h1 h2
  have hab : |Int.fract ((n2 : ℝ) * t) - Int.fract ((n1 : ℝ) * t)| < ε := by
    have : |b - a| < 1 := abs_lt.2 ⟨by linarith, by linarith⟩
    have hba : b - a = (Int.fract ((n2 : ℝ) * t) - Int.fract ((n1 : ℝ) * t)) * Q := by
      rw [ha, hb]; ring
    rw [hba, abs_mul, abs_of_pos hQ0] at this
    have h5 : |Int.fract ((n2 : ℝ) * t) - Int.fract ((n1 : ℝ) * t)| < 1 / Q := by
      rw [lt_div_iff₀ hQ0]; exact this
    have h6 : 1 / (Q : ℝ) < ε := by
      rw [div_lt_iff₀ hQ0]; rw [div_lt_iff₀ hε] at hQ; linarith
    linarith
  have hcast : (((n2 - n1 : ℕ) : ℝ)) = (n2 : ℝ) - n1 := by
    rw [Nat.cast_sub (by omega)]
  have key := nd_le_abs_sub (((n2 - n1 : ℕ) : ℝ) * t) (⌊(n2 : ℝ) * t⌋ - ⌊(n1 : ℝ) * t⌋)
  have : |((n2 - n1 : ℕ) : ℝ) * t - ((⌊(n2 : ℝ) * t⌋ - ⌊(n1 : ℝ) * t⌋ : ℤ) : ℝ)|
      = |Int.fract ((n2 : ℝ) * t) - Int.fract ((n1 : ℝ) * t)| := by
    rw [hcast, Int.fract, Int.fract]; push_cast; congr 1; ring
  rw [this] at key
  linarith

/-- **Theorem K (peak killing).** Let `z ∈ [1,∞)^d`, `N ≥ 1`, `F = F_N(z) < 1/2`. Then for every `R`
there is an integer `x > R` (in particular `x ≥ 1`) such that every maximiser `t` of `g_z` on `[0,N]`
has `‖x t‖ < F`, and for every such `x` the extended tuple `(z, x)` has `F_N(z, x) < F_N(z)`.
(The Bohr set `B` of the paper is `{x | ∀ t ∈ Maxers N z, ‖x t‖ < F}`.) -/
theorem thmK {N d : ℕ} (hN : 1 ≤ N) {z : Fin d → ℝ} (hz : ∀ i, 1 ≤ z i)
    (hF : FN N z < 1 / 2) (R : ℕ) :
    ∃ x : ℕ, R < x ∧ (∀ t ∈ Maxers N z, nd ((x : ℝ) * t) < FN N z) ∧
      FN N (app z x) < FN N z := by
  obtain ⟨x, hx, hB⟩ := exists_large_bohr (maxers_finite hN hz hF) (FN_pos hN hz) R
  refine ⟨x, hx, hB, FN_app_lt N z x fun t ht hg => ?_⟩
  rw [mul_comm]; exact hB t ⟨ht, hg⟩

/-! ## Corollaries K1 and K2 -/

/-- `Δ^N_d = inf_{z ∈ [1,∞)^d} F_N(z)`. -/
noncomputable def DeltaN (N d : ℕ) : ℝ := sInf {l | ∃ z : Fin d → ℝ, (∀ i, 1 ≤ z i) ∧ l = FN N z}

lemma one_le_app {d : ℕ} {z : Fin d → ℝ} (hz : ∀ i, 1 ≤ z i) {x : ℝ} (hx : 1 ≤ x) :
    ∀ i, 1 ≤ app z x i := by
  unfold app
  rw [Fin.forall_fin_succ']
  simp [hz, hx]

lemma deltaN_set_nonempty (N d : ℕ) :
    {l | ∃ z : Fin d → ℝ, (∀ i, 1 ≤ z i) ∧ l = FN N z}.Nonempty :=
  ⟨_, fun _ => 1, fun _ => le_refl _, rfl⟩

lemma deltaN_set_bdd (N d : ℕ) :
    BddBelow {l | ∃ z : Fin d → ℝ, (∀ i, 1 ≤ z i) ∧ l = FN N z} :=
  ⟨0, by rintro l ⟨z, _, rfl⟩; exact FN_nonneg N z⟩

lemma deltaN_le_FN (N d : ℕ) {z : Fin d → ℝ} (hz : ∀ i, 1 ≤ z i) : DeltaN N d ≤ FN N z :=
  csInf_le (deltaN_set_bdd N d) ⟨z, hz, rfl⟩

/-- **K1, weak form.** `Δ^N_{d+1} ≤ Δ^N_d`. -/
theorem deltaN_succ_le (N d : ℕ) : DeltaN N (d + 1) ≤ DeltaN N d := by
  refine le_csInf (deltaN_set_nonempty N d) ?_
  rintro l ⟨z, hz, rfl⟩
  exact le_trans (deltaN_le_FN N (d + 1) (one_le_app hz (le_refl 1))) (FN_app_le N z 1)

/-- For `d ≥ 1` the infimum `Δ^N_d` is below `1/2` (take all speeds `2`). -/
lemma deltaN_lt_half (N e : ℕ) : DeltaN N (e + 1) < 1 / 2 := by
  have hz : ∀ i : Fin (e + 1), 1 ≤ (fun _ => (2 : ℝ)) i := fun _ => by norm_num
  refine lt_of_le_of_lt (deltaN_le_FN N (e + 1) hz) ?_
  refine lt_of_le_of_ne (FN_le_half N _) fun heq => ?_
  obtain ⟨_, t, _, h1, h2⟩ := FN_mem N (fun _ : Fin (e + 1) => (2 : ℝ))
  rw [heq] at h1 h2
  have h2' := h2 0
  have hh : nd t = 1 / 2 := le_antisymm (nd_le_half t) h1
  have habs : |t - round t| = 1 / 2 := hh
  rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 2) |>.1 habs with h | h
  · have := nd_le_abs_sub (t * 2) (2 * round t + 1)
    have e : |t * 2 - ((2 * round t + 1 : ℤ) : ℝ)| = 0 := by push_cast; rw [abs_eq_zero]; linarith
    rw [e] at this; linarith [nd_nonneg (t * 2)]
  · have := nd_le_abs_sub (t * 2) (2 * round t - 1)
    have e : |t * 2 - ((2 * round t - 1 : ℤ) : ℝ)| = 0 := by push_cast; rw [abs_eq_zero]; linarith
    rw [e] at this; linarith [nd_nonneg (t * 2)]

/-- **K1, strict form.** If `Δ^N_d` is attained (`d ≥ 1`) then `Δ^N_{d+1} < Δ^N_d`. -/
theorem deltaN_succ_lt {N e : ℕ} (hN : 1 ≤ N) {z : Fin (e + 1) → ℝ} (hz : ∀ i, 1 ≤ z i)
    (hatt : FN N z = DeltaN N (e + 1)) : DeltaN N (e + 2) < DeltaN N (e + 1) := by
  have hF : FN N z < 1 / 2 := by rw [hatt]; exact deltaN_lt_half N e
  obtain ⟨x, hx, _, hlt⟩ := thmK hN hz hF 0
  have hx1 : (1 : ℝ) ≤ x := by exact_mod_cast hx
  calc DeltaN N (e + 2) ≤ FN N (app z x) := deltaN_le_FN N (e + 2) (one_le_app hz hx1)
    _ < FN N z := hlt
    _ = DeltaN N (e + 1) := hatt

lemma not_covered_one_of_FN_lt {d : ℕ} {z : Fin d → ℝ} (hδ : 0 < delta d)
    (h : FN 1 z < delta d) : ¬ Covered 1 (delta d) z := by
  rintro ⟨t, ⟨k, hk, h1, h2⟩, hall⟩
  have hk0 : k = 0 := by omega
  subst hk0
  have htK : t ∈ K (delta d) := ⟨0, h1, h2⟩
  have hmem : delta d ∈ SF 1 z := by
    refine ⟨hδ.le, t, ⟨by push_cast at h1 h2 ⊢; linarith, by push_cast at h1 h2 ⊢; linarith⟩,
      le_nd_of_mem_K hδ htK, fun i => le_nd_of_mem_K hδ (hall i)⟩
  exact absurd (le_FN hmem) (not_le.2 h)

/-- **K2 (one-round failure at infinity propagates).** If some `z ∈ [1,∞)^d` has
`F_1(z) ≤ δ_{d+1} = 1/(d+3)`, then for every `R` there is `z' ∈ [1,∞)^{d+1}` with a speed `> R`
and `F_1(z') < δ_{d+1}`, in particular `z'` is not covered in one round at level `δ_{d+1}`. -/
theorem K2 {d : ℕ} {z : Fin d → ℝ} (hz : ∀ i, 1 ≤ z i) (hF : FN 1 z ≤ delta (d + 1)) (R : ℕ) :
    ∃ z' : Fin (d + 1) → ℝ, (∀ i, 1 ≤ z' i) ∧ (∃ i, (R : ℝ) < z' i) ∧
      FN 1 z' < delta (d + 1) ∧ ¬ Covered 1 (delta (d + 1)) z' := by
  have hδ : delta (d + 1) < 1 / 2 := by
    unfold delta
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    push_cast; nlinarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
  obtain ⟨x, hx, _, hlt⟩ := thmK (le_refl 1) hz (lt_of_le_of_lt hF hδ) R
  have hx1 : (1 : ℝ) ≤ x := by exact_mod_cast Nat.one_le_of_lt hx
  have hxR : (R : ℝ) < x := by exact_mod_cast hx
  have hlt' : FN 1 (app z x) < delta (d + 1) := lt_of_lt_of_le hlt hF
  refine ⟨app z x, one_le_app hz hx1, ⟨Fin.last d, ?_⟩, hlt',
    not_covered_one_of_FN_lt (delta_pos _) hlt'⟩
  simpa [app] using hxR

/-- `N_{d+1} ≥ 2` once some `z` has `F_1(z) ≤ δ_{d+1}`. -/
theorem riffordN_succ_ge_two {d : ℕ} {z : Fin d → ℝ} (hz : ∀ i, 1 ≤ z i)
    (hF : FN 1 z ≤ delta (d + 1)) : 2 ≤ riffordN (d + 1) := by
  obtain ⟨z', hz', _, _, hnc⟩ := K2 hz hF 0
  unfold riffordN
  refine le_sInf ?_
  rintro b ⟨n, ⟨hn1, hn⟩, rfl⟩
  have hn2 : n ≠ 1 := fun h => hnc (by subst h; exact hn z' hz')
  have : 2 ≤ n := by omega
  show (2 : ℕ∞) ≤ (n : ℕ∞)
  exact_mod_cast this

end Delta5

#print axioms Delta5.thmK
#print axioms Delta5.deltaN_succ_le
#print axioms Delta5.deltaN_succ_lt
#print axioms Delta5.K2
#print axioms Delta5.riffordN_succ_ge_two
