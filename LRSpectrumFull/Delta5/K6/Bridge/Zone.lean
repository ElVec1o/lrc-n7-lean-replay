import LRSpectrumFull.Delta5.K6.Frame
import LRSpectrumFull.Delta5.Plan.K6.Defs
import LRSpectrumFull.Delta5.K7.Tiles

/-!
# K6.Bridge.Zone: from the certificate semantics (`Lonely`, `KSem`) to `Hit9`/`ZoneK6` and to `CaseKs 6`

(LEAN_K6BRIDGE, Sonnet 5.5, 2026-12-26.)  New file; nothing existing is changed.

* `ext`: a sorted 7-tuple `w : Fin 7 → ℝ` as a monotone sequence on `ℕ` (constant after index 6).
* `lonely_iff_hit9`: `Delta5.K6.Lonely` of the speeds `u 1 … u 7` is `Delta5.Plan.K6.Hit9 u` (for `Sorted7 u`).
* `nodeSem_covered`: a node of the certificate walker, for `w` inside its boxes, gives `Covered 2 (delta 7) w`.
* `CellsCover`, `covOn_of_cells`: a list of certified cells covering a region `R` gives `K7.CovOn R`.
* `hlow_of_cells`, `hfar_of_cells`, `caseKs6_of_cells`: the two zone hypotheses of
  `Delta5.N7acc.caseKs6_of_low_far` (N7/AccOverlap.lean), in exactly that form, and `CaseKs 6` from
  `St7R S7` plus certified cells.
* `caseKs6_of_K6`: the `Plan.K6.K6` statement (`∀ u, ZoneK6 u → Hit9 u`) gives `CaseKs 6`.
No sorry, no axiom, no native_decide.
-/

open CoveringAtInfinity Delta5.Plan.All

namespace Delta5.K6.Bridge
open Delta5.K6

/-! ## sorted tuples as monotone sequences -/

/-- the speeds `w 0 ≤ … ≤ w 6`, continued by `w 6`. -/
def ext (w : Fin 7 → ℝ) : ℕ → ℝ := fun i => if h : i < 7 then w ⟨i, h⟩ else w 6

lemma ext_of_lt (w : Fin 7 → ℝ) {i : ℕ} (h : i < 7) : ext w i = w ⟨i, h⟩ := by simp [ext, h]

lemma ext_fin (w : Fin 7 → ℝ) (i : Fin 7) : ext w i = w i := by
  rw [ext_of_lt w i.isLt]

lemma ext_mono {w : Fin 7 → ℝ} (hm : Monotone w) : Monotone (ext w) := by
  intro i j hij
  by_cases hj : j < 7
  · rw [ext_of_lt w (lt_of_le_of_lt hij hj), ext_of_lt w hj]
    exact hm (by simpa [Fin.le_def] using hij)
  · by_cases hi : i < 7
    · rw [ext_of_lt w hi]
      simp only [ext, hj, dite_false]
      exact hm (by simp [Fin.le_def]; omega)
    · simp [ext, hi, hj]

lemma ext_nonneg {w : Fin 7 → ℝ} (h : ∀ i, 0 ≤ w i) : ∀ i, 0 ≤ ext w i := by
  intro i
  by_cases hi : i < 7
  · rw [ext_of_lt w hi]; exact h _
  · simp only [ext, hi, dite_false]; exact h _

/-- any sorted 7-tuple `u 1 ≤ … ≤ u 7` extends to a monotone, nonnegative sequence on `ℕ`
(the statement used in the `NodeSem` semantics). -/
lemma sorted7_extends (u : ℕ → ℝ) (hu : Delta5.Plan.K6.Sorted7 u) :
    ∃ z : ℕ → ℝ, Monotone z ∧ (∀ i, 0 ≤ z i) ∧ ∀ j, j < 7 → z j = u (j + 1) := by
  obtain ⟨h0, h1, hs⟩ := hu
  have hmono : ∀ i j, 1 ≤ i → i ≤ j → j ≤ 7 → u i ≤ u j := by
    intro i j hi hij hj
    induction j, hij using Nat.le_induction with
    | base => exact le_rfl
    | succ k hk ih =>
      exact le_trans (ih (by omega)) (hs k (by omega) (by omega))
  refine ⟨fun j => u (min (j + 1) 7), ?_, ?_, ?_⟩
  · intro i j hij
    exact hmono _ _ (by omega) (by omega) (by omega)
  · intro i
    exact le_trans zero_le_one (le_trans h1 (hmono 1 _ le_rfl (by omega) (by omega)))
  · intro j hj
    simp only
    rw [show min (j + 1) 7 = j + 1 by omega]

/-! ## the clock and `Hit9` -/

lemma inR_iff (t : ℝ) : Delta5.K6.InR t ↔ Delta5.Plan.K6.InR t := by
  unfold Delta5.K6.InR Delta5.Plan.K6.InR KRounds
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨0, by norm_num, by push_cast; linarith, by push_cast; linarith⟩
    · exact ⟨1, by norm_num, by push_cast; linarith, by push_cast; linarith⟩
  · rintro ⟨k, hk, h1, h2⟩
    interval_cases k
    · left; norm_num at h1 h2; constructor <;> linarith
    · right; norm_num at h1 h2; constructor <;> linarith

lemma good_iff {t x : ℝ} (ht : 0 ≤ t) (hx : 0 ≤ x) : Delta5.Plan.K6.Good t x ↔ 1 / 9 ≤ nd (t * x) :=
  ⟨fun h => le_nd_of_mem_K (by norm_num) h, fun h => mem_K_of_le_nd (mul_nonneg ht hx) h⟩

lemma inR_nonneg {t : ℝ} (h : Delta5.K6.InR t) : 0 ≤ t := by
  rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith

/-- **Bridge.** For `Sorted7 u`, the certificate predicate `Lonely` on the speeds `u 1, …, u 7`
is exactly `Hit9 u`. -/
theorem lonely_iff_hit9 (u : ℕ → ℝ) (hu : Delta5.Plan.K6.Sorted7 u) :
    Lonely (fun j => u (j + 1)) ↔ Delta5.Plan.K6.Hit9 u := by
  obtain ⟨h0, h1, hs⟩ := hu
  have hpos : ∀ i, 1 ≤ i → i ≤ 7 → 0 ≤ u i := by
    intro i hi hi7
    have : u 1 ≤ u i := by
      induction i, hi using Nat.le_induction with
      | base => exact le_rfl
      | succ k hk ih => exact le_trans (ih (by omega)) (hs k hk (by omega))
    linarith
  constructor
  · rintro ⟨t, ht, hg⟩
    refine ⟨t, (inR_iff t).1 ht, fun i hi => ?_⟩
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · rw [h0]
      refine (good_iff (inR_nonneg ht) zero_le_one).2 ?_
      rcases ht with ⟨a, b⟩ | ⟨a, b⟩
      · obtain ⟨k, hk1, hk2⟩ : ∃ k : ℤ, (k : ℝ) + 1 / 9 ≤ t * 1 ∧ t * 1 ≤ k + 8 / 9 :=
          ⟨0, by push_cast; linarith, by push_cast; linarith⟩
        exact Delta5.K7.nd_ge_of_window k _ hk1 hk2
      · obtain ⟨k, hk1, hk2⟩ : ∃ k : ℤ, (k : ℝ) + 1 / 9 ≤ t * 1 ∧ t * 1 ≤ k + 8 / 9 :=
          ⟨1, by push_cast; linarith, by push_cast; linarith⟩
        exact Delta5.K7.nd_ge_of_window k _ hk1 hk2
    · have := hg (i - 1) (by omega)
      simp only at this
      rw [show i - 1 + 1 = i by omega] at this
      exact (good_iff (inR_nonneg ht) (hpos i hi0 hi)).2 this
  · rintro ⟨t, ht, hg⟩
    refine ⟨t, (inR_iff t).2 ht, fun j hj => ?_⟩
    have := (good_iff ((inR_iff t).2 ht |> inR_nonneg) (hpos (j + 1) (by omega) (by omega))).1 (hg (j + 1) (by omega))
    exact this

/-! ## nodes and `Covered` -/

lemma lonely_covered {w : Fin 7 → ℝ} (hpos : ∀ i, 0 ≤ w i) (h : Lonely (ext w)) :
    Covered 2 (delta 7) w := by
  obtain ⟨t, ht, hg⟩ := h
  have hd : delta 7 = 1 / 9 := by unfold delta; norm_num
  have ht0 := inR_nonneg ht
  refine ⟨t, ?_, fun i => ?_⟩
  · rw [hd]
    rcases ht with ⟨a, b⟩ | ⟨a, b⟩
    · exact ⟨0, by norm_num, by push_cast; linarith, by push_cast; linarith⟩
    · exact ⟨1, by norm_num, by push_cast; linarith, by push_cast; linarith⟩
  · rw [hd]
    have := hg i i.isLt
    rw [ext_fin] at this
    exact mem_K_of_le_nd (mul_nonneg ht0 (hpos i)) this

/-- membership of a sorted speed vector in a certified cell. -/
def CellMem (w : Fin 7 → ℝ) : KSt → Prop
  | .node bs b => InB (ext w) 0 bs ∧ b.ok (ext w bs.length)
  | .gch .. => False

/-- a certified node covers every sorted `w ≥ 1` that lies in it. -/
theorem nodeSem_covered {bs : List (ℚ × ℚ)} {b : Base} (h : NodeSem bs b) {w : Fin 7 → ℝ}
    (hm : Monotone w) (hw : ∀ i, 1 ≤ w i) (hB : InB (ext w) 0 bs) (hb : b.ok (ext w bs.length)) :
    Covered 2 (delta 7) w := by
  have hpos : ∀ i, 0 ≤ w i := fun i => le_trans zero_le_one (hw i)
  exact lonely_covered hpos (h (ext w) (ext_mono hm) (ext_nonneg hpos) hB hb)

/-- the data of a region: a list of cells (certificate roots) with every sorted `w` of the region in a cell. -/
def CellsCover (R : (Fin 7 → ℝ) → Prop) (cells : List KSt) : Prop :=
  ∀ w : Fin 7 → ℝ, Monotone w → (∀ i, 1 ≤ w i) → R w → ∃ c ∈ cells, CellMem w c

theorem covOn_of_cells (R : (Fin 7 → ℝ) → Prop) (cells : List KSt) (hs : ∀ c ∈ cells, KSem c)
    (hc : CellsCover R cells) : Delta5.K7.CovOn R := by
  intro w hm hw hR
  obtain ⟨c, hcm, hmem⟩ := hc w hm hw hR
  have hsem := hs c hcm
  cases c with
  | node bs b => exact nodeSem_covered hsem hm hw hmem.1 hmem.2
  | gch _ _ _ _ => exact hmem.elim

/-! ## the K = 6 zone -/

lemma eight_le_of_card_big (w : Fin 7 → ℝ) (hm : Monotone w) (hk : (big w).card = 6) : 8 ≤ w 1 := by
  by_contra h
  push_neg at h
  have hsub : big w ⊆ Finset.Ici (2 : Fin 7) := by
    intro j hj
    simp only [big, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    simp only [Finset.mem_Ici]
    by_contra hj2
    have : j ≤ 1 := by simp [Fin.le_def] at hj2 ⊢; omega
    have := hm this
    linarith
  have := Finset.card_le_card hsub
  rw [Fin.card_Ici, hk] at this
  omega

lemma lt_eight_of_card_big' (w : Fin 7 → ℝ) (hm : Monotone w) (hk : (big w).card = 6) : w 0 < 8 := by
  by_contra h
  push_neg at h
  have hsub : Finset.univ ⊆ big w := by
    intro j _
    simp only [big, Finset.mem_filter, Finset.mem_univ, true_and]
    exact le_trans h (hm (Fin.zero_le _))
  have := Finset.card_le_card hsub
  rw [hk] at this
  simp at this

lemma ext_zero (w : Fin 7 → ℝ) : ext w 0 = w 0 := by simp [ext]

lemma ext_one (w : Fin 7 → ℝ) : ext w 1 = w 1 := by simp [ext]

/-- the sorted `Fin 7` vector with the clock `u 0 = 1` in front. -/
def toU (w : Fin 7 → ℝ) : ℕ → ℝ := fun i => if i = 0 then 1 else ext w (i - 1)

lemma toU_succ (w : Fin 7 → ℝ) (i : ℕ) : toU w (i + 1) = ext w i := by simp [toU]

theorem zoneK6_of_big (w : Fin 7 → ℝ) (hm : Monotone w) (hw : ∀ i, 1 ≤ w i) (hk : (big w).card = 6) :
    Delta5.Plan.K6.ZoneK6 (toU w) := by
  have hmo := ext_mono hm
  have e1 : toU w 1 = w 0 := by rw [toU_succ, ext_zero]
  have e2 : toU w 2 = w 1 := by rw [toU_succ, ext_one]
  refine ⟨⟨by simp [toU], ?_, ?_⟩, ?_, ?_⟩
  · rw [e1]; exact hw 0
  · intro i hi1 hi7
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    rw [toU_succ, show j + 1 + 1 = (j + 1) + 1 from rfl, toU_succ]
    exact hmo (by omega)
  · rw [e1]; exact lt_eight_of_card_big' w hm hk
  · rw [e2]; exact eight_le_of_card_big w hm hk

theorem covered_of_hit9 (w : Fin 7 → ℝ) (h : Delta5.Plan.K6.Hit9 (toU w)) :
    Covered 2 (delta 7) w := by
  obtain ⟨t, ht, hg⟩ := h
  have hd : delta 7 = 1 / 9 := by unfold delta; norm_num
  refine ⟨t, ?_, fun i => ?_⟩
  · rw [hd]
    have := (inR_iff t).2 ht
    rcases this with ⟨a, b⟩ | ⟨a, b⟩
    · exact ⟨0, by norm_num, by push_cast; linarith, by push_cast; linarith⟩
    · exact ⟨1, by norm_num, by push_cast; linarith, by push_cast; linarith⟩
  · rw [hd]
    have := hg (i.val + 1) (by have := i.isLt; omega)
    rw [toU_succ, ext_fin] at this
    exact this

/-- `Plan.K6.K6` (the real-form target of the K = 6 plan) gives `CaseKs 6`. -/
theorem caseKs6_of_K6 (h : Delta5.Plan.K6.K6) : CaseKs 6 := by
  intro w hm hw hk
  exact covered_of_hit9 w (h _ (zoneK6_of_big w hm hw hk))

/-! ## `CaseKs 6` from `St7R S7` and certified cells -/

/-- hypothesis 1 of `Delta5.N7acc.caseKs6_of_low_far`. -/
def ZoneLow : Prop := Delta5.K7.CovOn (fun w => w 0 < 11 / 2 ∧ (big w).card = 6)

/-- hypothesis 2 of `Delta5.N7acc.caseKs6_of_low_far`. -/
def ZoneFar : Prop := Delta5.K7.CovOn (fun w => 11 / 2 ≤ w 0 ∧ w 0 < 8 ∧ 59 / 5 * w 0 < w 1)

theorem zoneLow_of_cells (cells : List KSt) (hs : ∀ c ∈ cells, KSem c)
    (hc : CellsCover (fun w => w 0 < 11 / 2 ∧ (big w).card = 6) cells) : ZoneLow :=
  covOn_of_cells _ cells hs hc

theorem zoneFar_of_cells (cells : List KSt) (hs : ∀ c ∈ cells, KSem c)
    (hc : CellsCover (fun w => 11 / 2 ≤ w 0 ∧ w 0 < 8 ∧ 59 / 5 * w 0 < w 1) cells) : ZoneFar :=
  covOn_of_cells _ cells hs hc

/-- `CaseKs 6` from `St7R S7`, `ZoneLow`, `ZoneFar` (same argument as `Delta5.N7acc.caseKs6_of_low_far`). -/
theorem caseKs6_of_zones (h7 : Delta5.K7.St7R Delta5.K7.S7) (hlow : ZoneLow) (hfar : ZoneFar) :
    CaseKs 6 := by
  intro w hm hw1 hk
  rcases lt_or_ge (w 0) (11 / 2) with h | h
  · exact hlow w hm hw1 ⟨h, hk⟩
  · rcases le_or_gt (w 1) (59 / 5 * w 0) with h2 | h2
    · exact Delta5.K7.s7Coverage h7 w hm hw1 ⟨h, h2⟩
    · exact hfar w hm hw1 ⟨h, lt_eight_of_card_big' w hm hk, h2⟩

/-- **Reduction.** `CaseKs 6` follows from `St7R S7` and two lists of certified cells, one for each zone. -/
theorem caseKs6_of_cells (h7 : Delta5.K7.St7R Delta5.K7.S7) (cl cf : List KSt)
    (sl : ∀ c ∈ cl, KSem c) (sf : ∀ c ∈ cf, KSem c)
    (cvl : CellsCover (fun w => w 0 < 11 / 2 ∧ (big w).card = 6) cl)
    (cvf : CellsCover (fun w => 11 / 2 ≤ w 0 ∧ w 0 < 8 ∧ 59 / 5 * w 0 < w 1) cf) : CaseKs 6 :=
  caseKs6_of_zones h7 (zoneLow_of_cells cl sl cvl) (zoneFar_of_cells cf sf cvf)

end Delta5.K6.Bridge

#print axioms Delta5.K6.Bridge.sorted7_extends
#print axioms Delta5.K6.Bridge.lonely_iff_hit9
#print axioms Delta5.K6.Bridge.nodeSem_covered
#print axioms Delta5.K6.Bridge.covOn_of_cells
#print axioms Delta5.K6.Bridge.caseKs6_of_K6
#print axioms Delta5.K6.Bridge.caseKs6_of_cells
