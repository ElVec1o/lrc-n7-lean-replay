import LRSpectrumFull.Delta5.Plan.All.Final

/-!
# K7.Tiles: `CaseKs 7` from Lemma U, the S7 coverage lemma and the two St statements

(K7_CLOSE, 2026-12-26.)  Written, not yet compiled by the writer's rules at the time of writing (see K7_CLOSE/REPORT.md).
Content:
* `St`, `S7`, `L26`: the pattern statements (base runner implicit, free runners `Fin (m - 1)`).
* `LemmaU`: statement only (hand proof: LEMMAS_REF section 3).
* `S7Coverage`: PROVED here (the hand proof of LEMMAS_REF section 4, 13 windows, window arithmetic `window_ok`).
* `caseKs7_of_tiles`: `CaseKs 7` follows from `LemmaU`, `S7Coverage`, `St 6 L26`, `St 7 S7`.
No sorry, no axiom, no native_decide.
-/

open CoveringAtInfinity

namespace Delta5.K7
open Delta5.Plan.All

/-- St(m; l) at level 1/9 -/
def St (m : ℕ) (l : List (ℕ × ℤ)) : Prop :=
  ∀ v X : Fin (m - 1) → ℝ, (∀ i, 1 ≤ v i) → Monotone v →
    ∃ e ∈ l, ∃ τ : ℝ, (e.2 : ℝ) + 1 / 9 ≤ τ ∧ τ ≤ (e.2 : ℝ) + 8 / 9 ∧
      ∀ i : Fin (m - 1), 1 / 9 ≤ nd ((e.1 : ℝ) * X i + τ * v i)

/-- St(7; S7) restricted to `v_2 = z_2/z_1 ≤ 59/5` (the certified statement: the K7 header carries the box row `531 x_1 ≥ 45`, i.e. `ρ_2 ≥ 5/59`).
The unrestricted `St 7 S7` is NOT what the certificate proves, so it must not be the hypothesis. -/
def St7R (l : List (ℕ × ℤ)) : Prop :=
  ∀ v X : Fin 6 → ℝ, (∀ i, 1 ≤ v i) → Monotone v → v 0 ≤ 59 / 5 →
    ∃ e ∈ l, ∃ τ : ℝ, (e.2 : ℝ) + 1 / 9 ≤ τ ∧ τ ≤ (e.2 : ℝ) + 8 / 9 ∧
      ∀ i : Fin 6, 1 / 9 ≤ nd ((e.1 : ℝ) * X i + τ * v i)

def S7 : List (ℕ × ℤ) :=
  [(1, 0), (2, 0), (3, 0), (4, 0), (5, -2), (6, -4), (1, 1), (2, 1), (3, 1), (2, -1), (3, -1), (4, -1), (7, -6)]

def L26 : List (ℕ × ℤ) := [(2, 0), (3, 0), (4, 0), (5, 0), (6, 0)]

def CovOn (R : (Fin 7 → ℝ) → Prop) : Prop :=
  ∀ w : Fin 7 → ℝ, Monotone w → (∀ i, 1 ≤ w i) → R w → Covered 2 (delta 7) w

/-- tile T3 (Lemma U): statement only; hand proof in LEMMAS_REF section 3, input `St 6 L26` -/
def LemmaU : Prop :=
  St 6 L26 → CovOn (fun w => 31 / 4 ≤ w 0 ∧ 59 / 5 * w 0 ≤ w 1)

/-- tile T4 (S7 coverage lemma) -/
def S7Coverage : Prop :=
  St7R S7 → CovOn (fun w => 11 / 2 ≤ w 0 ∧ w 1 ≤ 59 / 5 * w 0)

/-- distance to the nearest integer is at least `1/9` inside a window `[c + 1/9, c + 8/9]` -/
lemma nd_ge_of_window (c : ℤ) (x : ℝ) (h1 : (c : ℝ) + 1 / 9 ≤ x) (h2 : x ≤ (c : ℝ) + 8 / 9) :
    1 / 9 ≤ nd x := by
  unfold nd
  rcases le_or_gt (round x) c with h | h
  · have : ((round x : ℤ) : ℝ) ≤ c := by exact_mod_cast h
    rw [abs_of_nonneg (by linarith)]; linarith
  · have h' : (c : ℝ) + 1 ≤ ((round x : ℤ) : ℝ) := by exact_mod_cast h
    rw [abs_of_nonpos (by linarith)]; linarith

/-- the arithmetic of one window: abstract in `j k`, hypotheses discharged entry by entry -/
lemma window_ok (a p τ j k : ℝ) (ha : 11 / 2 ≤ a) (hp1 : 1 ≤ p) (hpu : p < (a - 1) / 9 + 1)
    (hpl : (a - 1) / 9 ≤ p) (hcase : 2 ≤ p ∨ p = 1) (hτ1 : k + 1 / 9 ≤ τ) (hτ2 : τ ≤ k + 8 / 9)
    (hlo : 0 ≤ (j - 1) * p + k) (hhi2 : 2 ≤ p → j * p + k ≤ 8 * (p - 1)) (hhi1 : p = 1 → j + k ≤ 4) :
    1 / 9 ≤ (j * p + τ) / a ∧ (j * p + τ) / a ≤ 8 / 9 := by
  have ha0 : 0 < a := by linarith
  constructor
  · rw [le_div_iff₀ ha0]; linarith
  · rw [div_le_iff₀ ha0]
    rcases hcase with h2 | hp
    · have := hhi2 h2
      linarith
    · have h4 := hhi1 hp
      subst hp
      linarith

/-- **S7 coverage lemma** (LEMMAS_REF section 4), PROVED from `St 7 S7`. -/
theorem s7Coverage : S7Coverage := by
  intro hSt w hmono hw1 hR
  obtain ⟨ha, hr59⟩ := hR
  have ha0 : 0 < w 0 := by linarith
  have hd : delta 7 = 1 / 9 := by unfold delta; norm_num
  set a := w 0 with ha_def
  set p : ℕ := ⌈(a - 1) / 9⌉₊ with hp_def
  have hpl : (a - 1) / 9 ≤ (p : ℝ) := Nat.le_ceil _
  have hpu : (p : ℝ) < (a - 1) / 9 + 1 := Nat.ceil_lt_add_one (by linarith)
  have hp0 : 0 < p := Nat.ceil_pos.2 (by linarith)
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp0
  have hcase : 2 ≤ (p : ℝ) ∨ (p : ℝ) = 1 := by
    rcases Nat.lt_or_ge p 2 with h | h
    · right; have : p = 1 := by omega
      rw [this]; norm_num
    · left; exact_mod_cast h
  have hv1 : ∀ i : Fin 6, 1 ≤ w i.succ / a := fun i =>
    (one_le_div ha0).2 (hmono (Fin.zero_le _))
  have hvm : Monotone (fun i : Fin 6 => w i.succ / a) := fun i j hij =>
    div_le_div_of_nonneg_right (hmono (Fin.succ_le_succ_iff.mpr hij)) ha0.le
  obtain ⟨⟨j, k⟩, he, τ, h1, h2, hnd⟩ := hSt (fun i => w i.succ / a) (fun i => p * w i.succ / a) hv1 hvm (by
    show w (Fin.succ 0) / a ≤ 59 / 5
    rw [div_le_iff₀ ha0]; have : w (Fin.succ 0) = w 1 := rfl
    rw [this]; linarith)
  simp only at h1 h2
  have key : 1 / 9 ≤ ((j : ℝ) * p + τ) / a ∧ ((j : ℝ) * p + τ) / a ≤ 8 / 9 := by
    simp only [S7, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at he
    rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    · push_cast at h1 h2
      refine window_ok a p τ _ _ ha hp1 hpu hpl hcase h1 h2 ?_ ?_ ?_
      · push_cast; norm_num <;> linarith
      · intro hh; push_cast; norm_num <;> linarith
      · intro hh; push_cast; norm_num <;> linarith
  obtain ⟨k1, k2⟩ := key
  have ht0 : 0 ≤ ((j : ℝ) * p + τ) / a := by linarith
  refine ⟨((j : ℝ) * p + τ) / a, ⟨0, by norm_num, by rw [hd]; norm_num; exact k1, by rw [hd]; norm_num; exact k2⟩, ?_⟩
  intro i
  rw [hd]
  refine mem_K_of_le_nd (mul_nonneg ht0 (by linarith [hw1 i])) ?_
  refine Fin.cases ?_ (fun i' => ?_) i
  · have e : ((j : ℝ) * p + τ) / a * w 0 = (j : ℝ) * p + τ := by
      show _ * a = _
      field_simp
    rw [e]
    have := nd_ge_of_window ((j : ℤ) * p + k) ((j : ℝ) * p + τ) (by push_cast; linarith) (by push_cast; linarith)
    exact this
  · have e : ((j : ℝ) * p + τ) / a * w i'.succ = (j : ℝ) * (p * w i'.succ / a) + τ * (w i'.succ / a) := by
      field_simp
    rw [e]
    exact hnd i'

/-- the sorted K = 7 case is the union of tiles T3 and T4 (all seven speeds are `≥ 8 > 31/4`) -/
theorem caseKs7_of_tiles (hU : LemmaU) (hS : S7Coverage) (h6 : St 6 L26) (h7 : St7R S7) : CaseKs 7 := by
  intro w hmono hw1 hcard
  have hall : ∀ i, 8 ≤ w i := by
    intro i
    have : big w = Finset.univ := Finset.eq_univ_of_card _ (by simpa using hcard)
    have hi : i ∈ big w := by rw [this]; exact Finset.mem_univ i
    simpa [big] using hi
  have h0 := hall 0
  rcases le_total (59 / 5 * w 0) (w 1) with h | h
  · exact hU h6 w hmono hw1 ⟨by linarith, h⟩
  · exact hS h7 w hmono hw1 ⟨by linarith, h⟩

end Delta5.K7

#print axioms Delta5.K7.caseKs7_of_tiles
#print axioms Delta5.K7.s7Coverage
