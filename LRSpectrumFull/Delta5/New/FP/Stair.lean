/-
  Delta5/New/FP/Stair: ROUND7/FABLE_PERFECT/PROOFS.md, Proposition 2.1 and the compactness
  half of Theorem 2.3.  Written by the LEAN_FP seat, 2026-12-25.

  * `FInf z`        : `F_inf(z) = sup_{t >= 0} min(‖t‖, min_i ‖t z_i‖)`  (`FInf_eq_sSup`).
  * `DeltaInf d`    : `Δ^inf_d = inf_{z in [1,inf)^d} F_inf(z)`.
  * `prop21`        : `Δ^N_d → Δ^inf_d`, for `d` with strictness `Δ^inf_{e+1} < Δ^inf_e` (e < d)
                      as hypothesis (this is (I2) of PROOFS.md for N = inf, NOT formalised).
  * `thm23_if`      : if every tuple `z ≥ 1` with `F_inf z = Δ^inf_d` has a neighbourhood on which
                      `F_q ≥ Δ^inf_d` for some `q` (the conclusion of Lemma 2.2(a) = CAI Theorem L,
                      NOT formalised), then `Δ^N_d = Δ^inf_d` for some finite `N`.
-/
import LRSpectrumFull.CoveringEffective
import LRSpectrumFull.Delta5.ThmK

open CoveringAtInfinity Set Filter Topology

namespace Delta5.FP
open Delta5

/-! ## `F_inf` and `Δ^inf` -/

/-- `F_inf(z)` as the supremum over all times `t ≥ 0`. -/
noncomputable def FInf {d : ℕ} (z : Fin d → ℝ) : ℝ :=
  sSup {l | 0 ≤ l ∧ ∃ t : ℝ, 0 ≤ t ∧ Good l z t}

/-- `Δ^inf_d`. -/
noncomputable def DeltaInf (d : ℕ) : ℝ :=
  sInf {l | ∃ z : Fin d → ℝ, (∀ i, 1 ≤ z i) ∧ l = FInf z}

lemma FN_mono {m n : ℕ} (h : m ≤ n) {d : ℕ} (z : Fin d → ℝ) : FN m z ≤ FN n z := by
  obtain ⟨h0, t, ⟨ht0, htm⟩, hg⟩ := FN_mem m z
  have : (m : ℝ) ≤ n := by exact_mod_cast h
  exact le_FN ⟨h0, t, ⟨ht0, by linarith⟩, hg⟩

lemma FInf_bdd {d : ℕ} (z : Fin d → ℝ) :
    BddAbove {l | 0 ≤ l ∧ ∃ t : ℝ, 0 ≤ t ∧ Good l z t} := by
  refine ⟨1 / 2, ?_⟩
  rintro l ⟨_, t, _, h1, _⟩
  exact le_trans h1 (nd_le_half t)

lemma FN_le_FInf (N : ℕ) {d : ℕ} (z : Fin d → ℝ) : FN N z ≤ FInf z := by
  obtain ⟨h0, t, ⟨ht0, _⟩, hg⟩ := FN_mem N z
  exact le_csSup (FInf_bdd z) ⟨h0, t, ht0, hg⟩

lemma FInf_le_half {d : ℕ} (z : Fin d → ℝ) : FInf z ≤ 1 / 2 := by
  refine csSup_le ⟨0, le_refl _, 0, le_refl _, nd_nonneg _, fun i => nd_nonneg _⟩ ?_
  rintro l ⟨_, t, _, h1, _⟩
  exact le_trans h1 (nd_le_half t)

/-- `F_inf = sup_N F_N`. -/
lemma FInf_eq_iSup {d : ℕ} (z : Fin d → ℝ) : FInf z = ⨆ N : ℕ, FN N z := by
  apply le_antisymm
  · refine csSup_le ⟨0, le_refl _, 0, le_refl _, nd_nonneg _, fun i => nd_nonneg _⟩ ?_
    rintro l ⟨h0, t, ht0, hg⟩
    refine le_trans (le_FN ⟨h0, t, ⟨ht0, Nat.le_ceil t⟩, hg⟩) ?_
    exact le_ciSup (f := fun N : ℕ => FN N z) ⟨1 / 2, by rintro _ ⟨N, rfl⟩; exact FN_le_half N z⟩ ⌈t⌉₊
  · exact ciSup_le fun N => FN_le_FInf N z

lemma exists_lt_FInf {d : ℕ} {z : Fin d → ℝ} {l : ℝ} (h : l < FInf z) : ∃ N : ℕ, l < FN N z := by
  rw [FInf_eq_iSup] at h
  exact exists_lt_of_lt_ciSup h

lemma deltaInf_set_nonempty (d : ℕ) :
    {l | ∃ z : Fin d → ℝ, (∀ i, 1 ≤ z i) ∧ l = FInf z}.Nonempty :=
  ⟨_, fun _ => 1, fun _ => le_refl _, rfl⟩

lemma deltaInf_set_bdd (d : ℕ) :
    BddBelow {l | ∃ z : Fin d → ℝ, (∀ i, 1 ≤ z i) ∧ l = FInf z} :=
  ⟨0, by rintro l ⟨z, _, rfl⟩; exact le_trans (FN_nonneg 0 z) (FN_le_FInf 0 z)⟩

lemma deltaInf_le_FInf (d : ℕ) {z : Fin d → ℝ} (hz : ∀ i, 1 ≤ z i) : DeltaInf d ≤ FInf z :=
  csInf_le (deltaInf_set_bdd d) ⟨z, hz, rfl⟩

lemma le_deltaInf {d : ℕ} {l : ℝ} (h : ∀ z : Fin d → ℝ, (∀ i, 1 ≤ z i) → l ≤ FInf z) :
    l ≤ DeltaInf d :=
  le_csInf (deltaInf_set_nonempty d) (by rintro _ ⟨z, hz, rfl⟩; exact h z hz)

lemma deltaInf_le_half (d : ℕ) : DeltaInf d ≤ 1 / 2 :=
  le_trans (deltaInf_le_FInf d (z := fun _ => 1) (fun _ => le_refl _)) (FInf_le_half _)

lemma deltaN_le_deltaInf (N d : ℕ) : DeltaN N d ≤ DeltaInf d := by
  refine le_csInf (deltaInf_set_nonempty d) ?_
  rintro _ ⟨z, hz, rfl⟩
  exact le_trans (deltaN_le_FN N d hz) (FN_le_FInf N z)

lemma deltaN_nonneg (N d : ℕ) : 0 ≤ DeltaN N d :=
  le_csInf (deltaN_set_nonempty N d) (by rintro l ⟨z, _, rfl⟩; exact FN_nonneg N z)

lemma half_le_nd_half : (1 : ℝ) / 2 ≤ nd (1 / 2) :=
  CoveringAtInfinity.le_nd_of_mem_K (by norm_num) ⟨0, by norm_num, by norm_num⟩

lemma half_le_deltaN_zero {N : ℕ} (hN : 1 ≤ N) : (1 : ℝ) / 2 ≤ DeltaN N 0 := by
  refine le_csInf (deltaN_set_nonempty N 0) ?_
  rintro l ⟨z, _, rfl⟩
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  exact le_FN ⟨by norm_num, 1 / 2, ⟨by norm_num, by linarith⟩, half_le_nd_half,
    fun i => i.elim0⟩

/-- `F_N` is lower semicontinuous. -/
theorem FN_lsc (N d : ℕ) : LowerSemicontinuous (fun z : Fin d → ℝ => FN N z) := by
  intro z0 y hy
  obtain ⟨_, t, ht, hg1, hg2⟩ := FN_mem N z0
  have hyF : (y + FN N z0) / 2 < FN N z0 := by linarith
  have hopen : IsOpen (⋂ i : Fin d, {z : Fin d → ℝ | (y + FN N z0) / 2 < nd (t * z i)}) :=
    isOpen_iInter_of_finite fun i =>
      isOpen_lt continuous_const (nd_continuous.comp (continuous_const.mul (continuous_apply i)))
  have hmem : z0 ∈ ⋂ i : Fin d, {z : Fin d → ℝ | (y + FN N z0) / 2 < nd (t * z i)} := by
    rw [Set.mem_iInter]
    intro i
    exact lt_of_lt_of_le hyF (hg2 i)
  filter_upwards [hopen.mem_nhds hmem] with z hz
  rw [Set.mem_iInter] at hz
  rcases lt_or_ge y 0 with hneg | hpos
  · exact lt_of_lt_of_le hneg (FN_nonneg N z)
  · have hyy : y < (y + FN N z0) / 2 := by linarith
    exact lt_of_lt_of_le hyy (le_FN ⟨by linarith, t, ht, (lt_of_lt_of_le hyF hg1).le,
      fun i => (hz i).le⟩)

lemma covered_of_le_FN {N d : ℕ} {l : ℝ} (hl : 0 < l) {z : Fin d → ℝ} (hz : ∀ i, 1 ≤ z i)
    (h : l ≤ FN N z) : Covered N l z := by
  obtain ⟨_, t, ⟨ht0, htN⟩, hg1, hg2⟩ := FN_mem N z
  obtain ⟨k, hk1, hk2⟩ := mem_K_of_le_nd ht0 (le_trans h hg1)
  have hkN : (k : ℝ) < N := by linarith
  refine ⟨t, ⟨k, by exact_mod_cast hkN, hk1, hk2⟩, fun i => ?_⟩
  have hzi : (0 : ℝ) ≤ z i := by linarith [hz i]
  exact mem_K_of_le_nd (mul_nonneg ht0 hzi) (le_trans h (hg2 i))

lemma le_FN_of_covered {N d : ℕ} {l : ℝ} (hl : 0 < l) {z : Fin d → ℝ}
    (h : Covered N l z) : l ≤ FN N z := by
  obtain ⟨t, ⟨k, hk, h1, h2⟩, hall⟩ := h
  have hkN : (k : ℝ) + 1 ≤ N := by exact_mod_cast hk
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  exact le_FN ⟨hl.le, t, ⟨by linarith, by linarith⟩,
    CoveringAtInfinity.le_nd_of_mem_K hl ⟨k, h1, h2⟩,
    fun i => CoveringAtInfinity.le_nd_of_mem_K hl (hall i)⟩

/-! ## The box step (shared by Proposition 2.1 and Theorem 2.3) -/

/-- Outside the box `[1,Q^(e+1)]^(e+1)` at level `l`, and below `l'` for `e`-tuples. -/
lemma outside_box (e : ℕ) {l l' : ℝ} (hl : 0 < l) (hll : l < l') (hl2 : l' ≤ 1 / 2) {N : ℕ}
    (hyp : ∀ w : Fin e → ℝ, (∀ i, 1 ≤ w i) → l' ≤ FN N w)
    (z : Fin (e + 1) → ℝ) (hz : ∀ i, 1 ≤ z i)
    (hbig : ∃ i, ((⌈1 / (2 * (l' - l))⌉₊ : ℝ)) ^ (e + 1) ≤ z i) : l ≤ FN N z :=
  le_FN_of_covered hl (theoremC_effective e N hl hll hl2
    (fun w hw => covered_of_le_FN (by linarith) hw (hyp w hw)) z hz hbig)

/-- Compactness: if `l` is a strict lower bound of `F_inf` on the box, some `N` serves for the whole
box, and every larger `N` too. -/
lemma box_uniform {d : ℕ} {l B : ℝ}
    (h : ∀ z : Fin d → ℝ, (∀ i, 1 ≤ z i) → (∀ i, z i ≤ B) →
      ∃ N : ℕ, z ∈ interior {w : Fin d → ℝ | l ≤ FN N w}) :
    ∃ N : ℕ, ∀ n, N ≤ n → ∀ z : Fin d → ℝ, (∀ i, 1 ≤ z i) → (∀ i, z i ≤ B) → l ≤ FN n z := by
  classical
  have hc : IsCompact (Icc (fun _ : Fin d => (1 : ℝ)) (fun _ => B)) := isCompact_Icc
  have hdir : Directed (· ⊆ ·) (fun N : ℕ => interior {w : Fin d → ℝ | l ≤ FN N w}) := by
    intro a b
    refine ⟨max a b, interior_mono ?_, interior_mono ?_⟩
    · intro w hw; exact le_trans hw (FN_mono (le_max_left a b) w)
    · intro w hw; exact le_trans hw (FN_mono (le_max_right a b) w)
  obtain ⟨N, hN⟩ := hc.elim_directed_cover _ (fun N => isOpen_interior) (by
    intro z hz
    obtain ⟨N, hN⟩ := h z (fun i => hz.1 i) (fun i => hz.2 i)
    exact mem_iUnion.2 ⟨N, hN⟩) hdir
  refine ⟨N, fun n hn z hz1 hzB => ?_⟩
  have := interior_subset (hN ⟨fun i => hz1 i, fun i => hzB i⟩)
  exact le_trans this (FN_mono hn z)

/-! ## Proposition 2.1 -/

/-- Induction step data: `Δ^n_e → Δ^inf_e` gives it for `e + 1`. -/
theorem prop21_aux (d : ℕ) (hstrict : ∀ e, e < d → DeltaInf (e + 1) < DeltaInf e) :
    ∀ l : ℝ, l < DeltaInf d → ∃ N : ℕ, ∀ n, N ≤ n → l ≤ DeltaN n d := by
  induction d with
  | zero =>
    intro l hl
    have h0 : DeltaInf 0 = 1 / 2 := by
      apply le_antisymm (deltaInf_le_half 0)
      refine le_deltaInf fun z _ => ?_
      rw [FInf_eq_iSup]
      refine le_trans (half_le_deltaN_zero (le_refl 1)) (le_trans (deltaN_le_FN 1 0 (z := z) (fun i => i.elim0)) ?_)
      exact le_ciSup (f := fun N : ℕ => FN N z) ⟨1 / 2, by rintro _ ⟨N, rfl⟩; exact FN_le_half N z⟩ 1
    rw [h0] at hl
    exact ⟨1, fun n hn => le_trans hl.le (half_le_deltaN_zero hn)⟩
  | succ e ih =>
    intro l hl
    have hs := hstrict e (Nat.lt_succ_self e)
    have ih' := ih (fun e' he' => hstrict e' (lt_trans he' (Nat.lt_succ_self e)))
    rcases le_or_gt l 0 with hl0 | hl0
    · exact ⟨0, fun n _ => le_trans hl0 (deltaN_nonneg n _)⟩
    set l' : ℝ := (max l (DeltaInf (e + 1)) + DeltaInf e) / 2 with hl'
    have hmax : max l (DeltaInf (e + 1)) < DeltaInf e := max_lt (lt_trans hl hs) hs
    have hll : l < l' := by
      have := le_max_left l (DeltaInf (e + 1)); rw [hl']; linarith
    have hl'e : l' < DeltaInf e := by rw [hl']; linarith
    have hl2 : l' ≤ 1 / 2 := by
      have := deltaInf_le_half e; linarith
    obtain ⟨N', hN'⟩ := ih' l' hl'e
    set Q : ℝ := ((⌈1 / (2 * (l' - l))⌉₊ : ℕ) : ℝ) ^ (e + 1) with hQ
    -- the box
    have hbox : ∃ N'' : ℕ, ∀ n, N'' ≤ n → ∀ z : Fin (e + 1) → ℝ, (∀ i, 1 ≤ z i) →
        (∀ i, z i ≤ Q) → l ≤ FN n z := by
      refine box_uniform fun z hz1 _ => ?_
      have hlt : l < FInf z := lt_of_lt_of_le hl (deltaInf_le_FInf (e + 1) hz1)
      obtain ⟨N, hN⟩ := exists_lt_FInf hlt
      refine ⟨N, ?_⟩
      have hopen : IsOpen {w : Fin (e + 1) → ℝ | l < FN N w} :=
        (FN_lsc N (e + 1)).isOpen_preimage l
      exact interior_maximal (fun w (hw : l < FN N w) => le_of_lt hw) hopen (show z ∈ {w : Fin (e + 1) → ℝ | l < FN N w} from hN)
    obtain ⟨N'', hN''⟩ := hbox
    refine ⟨max N' N'', fun n hn => ?_⟩
    refine le_csInf (deltaN_set_nonempty n (e + 1)) ?_
    rintro _ ⟨z, hz, rfl⟩
    by_cases hB : ∀ i, z i ≤ Q
    · exact hN'' n (le_trans (le_max_right _ _) hn) z hz hB
    · push Not at hB
      obtain ⟨i, hi⟩ := hB
      exact outside_box e hl0 hll hl2
        (fun w hw => le_trans (hN' n (le_trans (le_max_left _ _) hn)) (deltaN_le_FN n e hw))
        z hz ⟨i, hi.le⟩

/-- **Proposition 2.1** (PROOFS.md section 2): `Δ^N_d → Δ^inf_d`, given strictness of
`Δ^inf` in dimensions `≤ d` (input (I2) for `N = inf`, not formalised). -/
theorem prop21 (d : ℕ) (hstrict : ∀ e, e < d → DeltaInf (e + 1) < DeltaInf e) :
    Tendsto (fun N : ℕ => DeltaN N d) atTop (𝓝 (DeltaInf d)) := by
  refine tendsto_order.2 ⟨fun l hl => ?_, fun l hl => ?_⟩
  · obtain ⟨N, hN⟩ := prop21_aux d hstrict ((l + DeltaInf d) / 2) (by linarith)
    exact eventually_atTop.2 ⟨N, fun n hn => lt_of_lt_of_le (by linarith) (hN n hn)⟩
  · exact Eventually.of_forall fun n => lt_of_le_of_lt (deltaN_le_deltaInf n d) hl

/-! ## Theorem 2.3, "if" half, with the local covering of Lemma 2.2(a) as hypothesis -/

/-- **Theorem 2.3(ii), "if" (PROOFS.md), modulo Lemma 2.2(a).**  Assume strictness of `Δ^inf`
(input (I2), N = inf) and that every extremal `z` (`F_inf z = Δ^inf_{e+1}`) has a neighbourhood on which
`F_q ≥ Δ^inf_{e+1}` for some `q` (this is the conclusion of Lemma 2.2(a) = CAI Theorem L under the
order condition; neither is formalised).  Then `Δ^n_{e+1} = Δ^inf_{e+1}` for all large `n`. -/
theorem thm23_if (e : ℕ) (hstrict : ∀ e', e' < e + 1 → DeltaInf (e' + 1) < DeltaInf e')
    (hloc : ∀ z : Fin (e + 1) → ℝ, (∀ i, 1 ≤ z i) → FInf z = DeltaInf (e + 1) →
      ∃ q : ℕ, z ∈ interior {w : Fin (e + 1) → ℝ | DeltaInf (e + 1) ≤ FN q w}) :
    ∃ N : ℕ, ∀ n, N ≤ n → DeltaN n (e + 1) = DeltaInf (e + 1) := by
  set δ := DeltaInf (e + 1) with hδ
  have hs := hstrict e (Nat.lt_succ_self e)
  rcases le_or_gt δ 0 with hδ0 | hδ0
  · refine ⟨0, fun n _ => le_antisymm (deltaN_le_deltaInf n _) (le_trans hδ0 (deltaN_nonneg n _))⟩
  set l' : ℝ := (δ + DeltaInf e) / 2 with hl'
  have hll : δ < l' := by rw [hl']; linarith
  have hl'e : l' < DeltaInf e := by rw [hl']; linarith
  have hl2 : l' ≤ 1 / 2 := by have := deltaInf_le_half e; linarith
  obtain ⟨N', hN'⟩ := prop21_aux e (fun e' he' => hstrict e' (lt_trans he' (Nat.lt_succ_self e)))
    l' hl'e
  set Q : ℝ := ((⌈1 / (2 * (l' - δ))⌉₊ : ℕ) : ℝ) ^ (e + 1) with hQ
  obtain ⟨N'', hN''⟩ : ∃ N'' : ℕ, ∀ n, N'' ≤ n → ∀ z : Fin (e + 1) → ℝ, (∀ i, 1 ≤ z i) →
      (∀ i, z i ≤ Q) → δ ≤ FN n z := by
    refine box_uniform fun z hz1 _ => ?_
    rcases (deltaInf_le_FInf (e + 1) hz1).lt_or_eq with hlt | heq
    · obtain ⟨N, hN⟩ := exists_lt_FInf hlt
      exact ⟨N, interior_maximal (fun w (hw : δ < FN N w) => le_of_lt hw)
        ((FN_lsc N (e + 1)).isOpen_preimage δ) (show z ∈ {w : Fin (e + 1) → ℝ | δ < FN N w} from hN)⟩
    · exact hloc z hz1 heq.symm
  refine ⟨max N' N'', fun n hn => le_antisymm (deltaN_le_deltaInf n _) ?_⟩
  refine le_csInf (deltaN_set_nonempty n (e + 1)) ?_
  rintro _ ⟨z, hz, rfl⟩
  by_cases hB : ∀ i, z i ≤ Q
  · exact hN'' n (le_trans (le_max_right _ _) hn) z hz hB
  · push Not at hB
    obtain ⟨i, hi⟩ := hB
    exact outside_box e hδ0 hll hl2
      (fun w hw => le_trans (hN' n (le_trans (le_max_left _ _) hn)) (deltaN_le_FN n e hw))
      z hz ⟨i, hi.le⟩

end Delta5.FP

#print axioms Delta5.FP.prop21
#print axioms Delta5.FP.thm23_if
#print axioms Delta5.FP.FInf_eq_iSup
