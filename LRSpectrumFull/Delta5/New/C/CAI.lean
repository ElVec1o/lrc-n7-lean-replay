/-
  Delta5/New/C/CAI: ROUND7/PERFECT_A/PROOFS.md section 1 (finite N), refereed CORRECT in
  ROUND7/REF_PERFECT_A/REPORT.md.  Written 2026-12-25 by the LEAN_NEW_C seat, NOT YET COMPILED.

  * Fact 1.0      `covered_iff_le_FN`: for `0 < l ≤ 1/2`, `z` is covered in `N` rounds at level `l`
                  iff `l ≤ F_N(z)` (`FN` of `Delta5/ThmK.lean`).
  * Fact 1.1(a')  `FN_lsc`: `F_N` is lower semicontinuous (all that attainment needs).
  * Thm 1.3(i)    `deltaN_attained`: for `N ≥ 1` and every `d`, `Δ^N_d = inf F_N` is attained.
  * Thm 1.3(ii)   `deltaN_strictAnti`: `Δ^N_{d+1} < Δ^N_d`.
  * Thm 1.3(iii)  `covAtInf_iff`: for `0 < l < 1/2`, covering at infinity in dimension `d = e+1`
                  in `N` rounds at level `l` holds iff `l < Δ^N_e`.  (Stated for every `e ≥ 0`;
                  the paper's `d ≥ 2` is not needed.  "Outside a compact set" is in the form
                  "some coordinate `> R`", as in `CoveringAtInfinity.coveringAtInfinity_of_riffordN`.)
  Lemma 1.2(a) (killing the maximisers) is the existing `Delta5.thmK`; Theorem C is the existing
  `CoveringAtInfinity.theoremC`.  The case N = ∞ (not new, Giri-Kravitz) is not formalised.

  Imports: LRSpectrumFull.Delta5.ThmK (olean present; it imports only CoveringAtInfinity).
-/
import LRSpectrumFull.Delta5.ThmK

open CoveringAtInfinity Set Filter Topology

namespace Delta5.NewC

/-- Covered in `N` rounds at level `l ≥ 0` implies `l ≤ F_N(z)`. -/
lemma le_FN_of_covered {N d : ℕ} {l : ℝ} (hl : 0 ≤ l) {z : Fin d → ℝ}
    (h : Covered N l z) : l ≤ FN N z := by
  rcases hl.lt_or_eq with hl | hl
  · obtain ⟨t, ⟨k, hk, h1, h2⟩, hall⟩ := h
    have hkN : (k : ℝ) + 1 ≤ N := by exact_mod_cast hk
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    exact le_FN ⟨hl.le, t, ⟨by linarith, by linarith⟩,
      CoveringAtInfinity.le_nd_of_mem_K hl ⟨k, h1, h2⟩,
      fun i => CoveringAtInfinity.le_nd_of_mem_K hl (hall i)⟩
  · rw [← hl]; exact FN_nonneg N z

/-- `0 < l ≤ F_N(z)` and `z ≥ 1` imply covered in `N` rounds at level `l`. -/
lemma covered_of_le_FN {N d : ℕ} {l : ℝ} (hl : 0 < l) {z : Fin d → ℝ} (hz : ∀ i, 1 ≤ z i)
    (h : l ≤ FN N z) : Covered N l z := by
  obtain ⟨_, t, ⟨ht0, htN⟩, hg1, hg2⟩ := FN_mem N z
  obtain ⟨k, hk1, hk2⟩ := mem_K_of_le_nd ht0 (le_trans h hg1)
  have hkN : (k : ℝ) < N := by linarith
  refine ⟨t, ⟨k, by exact_mod_cast hkN, hk1, hk2⟩, fun i => ?_⟩
  have hzi : (0 : ℝ) ≤ z i := by linarith [hz i]
  exact mem_K_of_le_nd (mul_nonneg ht0 hzi) (le_trans h (hg2 i))

/-- **Fact 1.0.** -/
theorem covered_iff_le_FN {N d : ℕ} {l : ℝ} (hl : 0 < l) {z : Fin d → ℝ} (hz : ∀ i, 1 ≤ z i) :
    Covered N l z ↔ l ≤ FN N z :=
  ⟨le_FN_of_covered hl.le, covered_of_le_FN hl hz⟩

/-- `F_N` is lower semicontinuous. -/
theorem FN_lsc (N d : ℕ) : LowerSemicontinuous (fun z : Fin d → ℝ => FN N z) := by
  rw [lowerSemicontinuous_iff]
  intro z0
  rw [lowerSemicontinuousAt_iff]
  intro y hy
  obtain ⟨_, t, ht, hg1, hg2⟩ := FN_mem N z0
  have hyF0 : y < FN N z0 := hy
  have hyy : y < (y + FN N z0) / 2 := by linarith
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
  · refine lt_of_lt_of_le hyy (le_FN ⟨by linarith, t, ht, (lt_of_lt_of_le hyF hg1).le,
      fun i => (hz i).le⟩)

lemma half_le_nd_half : (1 : ℝ) / 2 ≤ nd (1 / 2) :=
  CoveringAtInfinity.le_nd_of_mem_K (by norm_num) ⟨0, by norm_num, by norm_num⟩

lemma half_le_deltaN_zero {N : ℕ} (hN : 1 ≤ N) : (1 : ℝ) / 2 ≤ DeltaN N 0 := by
  refine le_csInf (deltaN_set_nonempty N 0) ?_
  rintro l ⟨z, _, rfl⟩
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  exact le_FN ⟨by norm_num, 1 / 2, ⟨by norm_num, by linarith⟩, half_le_nd_half,
    fun i => i.elim0⟩

lemma deltaN_one_lt_zero {N : ℕ} (hN : 1 ≤ N) : DeltaN N 1 < DeltaN N 0 :=
  lt_of_lt_of_le (deltaN_lt_half N 0) (half_le_deltaN_zero hN)

lemma deltaN_nonneg' (N d : ℕ) : 0 ≤ DeltaN N d :=
  le_csInf (deltaN_set_nonempty N d) (by rintro l ⟨z, _, rfl⟩; exact FN_nonneg N z)

lemma deltaN_le_half' (N d : ℕ) : DeltaN N d ≤ 1 / 2 :=
  le_trans (deltaN_le_FN N d (z := fun _ => 1) (fun _ => le_refl _)) (FN_le_half N _)

/-- `Δ^N_d` is attained. -/
def Attained (N d : ℕ) : Prop := ∃ z : Fin d → ℝ, (∀ i, 1 ≤ z i) ∧ FN N z = DeltaN N d

lemma attained_zero (N : ℕ) : Attained N 0 := by
  refine ⟨fun _ => 1, fun _ => le_refl _, le_antisymm ?_ (deltaN_le_FN N 0 (fun _ => le_refl _))⟩
  refine le_csInf (deltaN_set_nonempty N 0) ?_
  rintro l ⟨z, _, rfl⟩
  have hz : z = fun _ => (1 : ℝ) := funext fun i => i.elim0
  rw [hz]

/-- (i) at `e` gives (ii) at `e`. -/
theorem deltaN_succ_lt_of_attained {N : ℕ} (hN : 1 ≤ N) :
    ∀ (e : ℕ), Attained N e → DeltaN N (e + 1) < DeltaN N e
  | 0, _ => deltaN_one_lt_zero hN
  | _ + 1, ⟨_, hz, hatt⟩ => deltaN_succ_lt hN hz hatt

/-- (ii) at `e` gives (i) at `e + 1` (Theorem C plus lower semicontinuity on a box). -/
theorem attained_succ {N : ℕ} (hN : 1 ≤ N) {e : ℕ} (h : Attained N e) : Attained N (e + 1) := by
  have hlt := deltaN_succ_lt_of_attained hN e h
  have hD1 := deltaN_nonneg' N (e + 1)
  have hD0 := deltaN_le_half' N e
  have hl0 : 0 < (2 * DeltaN N (e + 1) + DeltaN N e) / 3 := by linarith
  have hll : (2 * DeltaN N (e + 1) + DeltaN N e) / 3 < (DeltaN N (e + 1) + 2 * DeltaN N e) / 3 := by
    linarith
  have hyp : ∀ w : Fin e → ℝ, (∀ i, 1 ≤ w i) →
      Covered N ((DeltaN N (e + 1) + 2 * DeltaN N e) / 3) w := fun w hw =>
    covered_of_le_FN (by linarith) hw (by have := deltaN_le_FN N e hw; linarith)
  obtain ⟨R, hR⟩ := theoremC e N hl0 hll hyp
  have hout : ∀ z : Fin (e + 1) → ℝ, (∀ i, 1 ≤ z i) → (∃ i, R < z i) →
      (2 * DeltaN N (e + 1) + DeltaN N e) / 3 ≤ FN N z := fun z hz hi =>
    le_FN_of_covered hl0.le (hR z hz hi)
  have hBc : IsCompact (Icc (fun _ : Fin (e + 1) => (1 : ℝ)) (fun _ => max R 1)) := isCompact_Icc
  have hBne : (Icc (fun _ : Fin (e + 1) => (1 : ℝ)) (fun _ => max R 1)).Nonempty :=
    ⟨fun _ => 1, fun _ => le_refl _, fun _ => le_max_right _ _⟩
  obtain ⟨a, haB, hamin⟩ := LowerSemicontinuousOn.exists_isMinOn hBne hBc
    ((FN_lsc N (e + 1)).lowerSemicontinuousOn _)
  have ha1 : ∀ i, 1 ≤ a i := fun i => haB.1 i
  -- some tuple has `F_N` below `l`, and it lies in the box
  obtain ⟨_, ⟨z, hz, rfl⟩, hzl⟩ := exists_lt_of_csInf_lt (deltaN_set_nonempty N (e + 1))
    (show DeltaN N (e + 1) < (2 * DeltaN N (e + 1) + DeltaN N e) / 3 by linarith)
  have hzB : z ∈ Icc (fun _ : Fin (e + 1) => (1 : ℝ)) (fun _ => max R 1) := by
    have hle : ∀ i, z i ≤ max R 1 := by
      by_contra hc
      push_neg at hc
      obtain ⟨i, hi⟩ := hc
      exact absurd (hout z hz ⟨i, lt_of_le_of_lt (le_max_left R 1) hi⟩) (not_le.2 hzl)
    exact ⟨fun i => hz i, fun i => hle i⟩
  have haz : FN N a ≤ FN N z := isMinOn_iff.1 hamin z hzB
  refine ⟨a, ha1, le_antisymm ?_ (deltaN_le_FN N (e + 1) ha1)⟩
  refine le_csInf (deltaN_set_nonempty N (e + 1)) ?_
  rintro l0 ⟨z', hz', rfl⟩
  by_cases hB' : ∀ i, z' i ≤ max R 1
  · exact isMinOn_iff.1 hamin z' ⟨fun i => hz' i, fun i => hB' i⟩
  · push_neg at hB'
    obtain ⟨i, hi⟩ := hB'
    have := hout z' hz' ⟨i, lt_of_le_of_lt (le_max_left R 1) hi⟩
    linarith

/-- **Theorem 1.3(i)** (finite `N ≥ 1`). -/
theorem deltaN_attained {N : ℕ} (hN : 1 ≤ N) : ∀ d, Attained N d
  | 0 => attained_zero N
  | e + 1 => attained_succ hN (deltaN_attained hN e)

/-- **Theorem 1.3(ii)** (finite `N ≥ 1`). -/
theorem deltaN_strictAnti {N : ℕ} (hN : 1 ≤ N) (d : ℕ) : DeltaN N (d + 1) < DeltaN N d :=
  deltaN_succ_lt_of_attained hN d (deltaN_attained hN d)

/-- Covering at infinity in dimension `d`, `N` rounds, level `l`. -/
def CovAtInf (N d : ℕ) (l : ℝ) : Prop :=
  ∃ R : ℝ, ∀ z : Fin d → ℝ, (∀ i, 1 ≤ z i) → (∃ i, R < z i) → Covered N l z

/-- **Theorem 1.3(iii)** (finite `N ≥ 1`), dimension `d = e + 1`. -/
theorem covAtInf_iff {N : ℕ} (hN : 1 ≤ N) (e : ℕ) {l : ℝ} (hl0 : 0 < l) (hl1 : l < 1 / 2) :
    CovAtInf N (e + 1) l ↔ l < DeltaN N e := by
  constructor
  · rintro ⟨R, hR⟩
    by_contra hge
    push_neg at hge
    obtain ⟨w, hw, hatt⟩ := deltaN_attained hN e
    have hF : FN N w < 1 / 2 := by rw [hatt]; linarith
    obtain ⟨x, hx, _, hlt⟩ := thmK hN hw hF ⌈R⌉₊
    have hxR : R < (x : ℝ) := lt_of_le_of_lt (Nat.le_ceil R) (by exact_mod_cast hx)
    have hx1 : (1 : ℝ) ≤ x := by exact_mod_cast Nat.one_le_of_lt hx
    have hcov := hR (app w x) (one_le_app hw hx1) ⟨Fin.last e, by simpa [app] using hxR⟩
    have := le_FN_of_covered hl0.le hcov
    linarith
  · intro hlt
    have hyp : ∀ w : Fin e → ℝ, (∀ i, 1 ≤ w i) → Covered N ((l + DeltaN N e) / 2) w :=
      fun w hw => covered_of_le_FN (by linarith) hw
        (by have := deltaN_le_FN N e hw; linarith)
    obtain ⟨R, hR⟩ := theoremC e N hl0 (by linarith) hyp
    exact ⟨R, hR⟩

/-- **Corollary 1.5**: one round at infinity at Rifford's level `δ_d` (`d = e + 1`) holds iff
`δ_d < Δ^1_{d-1}`.  (Corollary 1.6 is the existing `Delta5.riffordN_succ_ge_two`.) -/
theorem oneRound_atInf_iff (e : ℕ) :
    CovAtInf 1 (e + 1) (delta (e + 1)) ↔ delta (e + 1) < DeltaN 1 e := by
  refine covAtInf_iff (le_refl 1) e (delta_pos _) ?_
  unfold delta
  rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
  push_cast
  nlinarith [(Nat.cast_nonneg e : (0 : ℝ) ≤ e)]

end Delta5.NewC
