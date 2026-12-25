import LRSpectrumFull.Delta5.K5.PFSound2

/-!
# K5.PFTable: Lemma S (shift) and derived table lists (LEAN_K5B, 2026-12-26)

A PF table entry may be a shift/reflection of a pinned pattern.  `derivedB l0 l = true` makes `StD 9 4 l`
follow from `StD 9 4 l0`; the data module proves `∀ l ∈ tbl, ∃ l0 ∈ pins, derivedB l0 l = true` by `decide +kernel`.
-/

open CoveringAtInfinity

namespace Delta5.Plan.K5

def shiftList (c : ℤ) (l : List Entry) : List Entry := l.map fun e => (e.1, e.2 + (e.1 : ℤ) * c)

/-- Lemma S: substituting `X ↦ X + c w` shifts the windows by `j c` -/
theorem shift_sound {D m : ℕ} (c : ℤ) {l : List Entry} (h : StD D m l) : StD D m (shiftList c l) := by
  intro w hw X
  obtain ⟨e, he, τ, h1, h2, hg⟩ := h w hw (fun i => X i + (c:ℝ) * w i)
  refine ⟨(e.1, e.2 + (e.1:ℤ) * c), List.mem_map.2 ⟨e, he, rfl⟩, τ + (e.1:ℝ) * c, ?_, ?_, fun i => ?_⟩
  · push_cast; linarith
  · push_cast; linarith
  · have := hg i
    have eq : (e.1:ℝ) * (X i + (c:ℝ) * w i) + τ * w i = (e.1:ℝ) * X i + (τ + (e.1:ℝ) * c) * w i := by ring
    rw [eq] at this
    exact this

/-- `l` is a shift of a reflection (or not) of `l0`, decided on the first entry -/
def derivedB (l0 l : List Entry) : Bool :=
  [false, true].any fun r =>
    match leff r l0, l with
    | a :: _, b :: _ =>
        decide (a.1 ≠ 0) && decide (l = shiftList ((b.2 - a.2) / (a.1 : ℤ)) (leff r l0))
    | _, _ => false

theorem derivedB_sound {l0 l : List Entry} (h0 : StD 9 4 l0) (h : derivedB l0 l = true) : StD 9 4 l := by
  unfold derivedB at h
  simp only [List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true] at h
  rcases h with h | h
  · revert h
    cases hh : leff false l0 with
    | nil => simp
    | cons a t =>
      cases l with
      | nil => simp
      | cons b l' =>
        intro h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        have := shift_sound ((b.2 - a.2) / (a.1 : ℤ)) (leff_sound (r := false) h0)
        rw [hh] at this
        rw [h.2]; exact this
  · revert h
    cases hh : leff true l0 with
    | nil => simp
    | cons a t =>
      cases l with
      | nil => simp
      | cons b l' =>
        intro h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        have := shift_sound ((b.2 - a.2) / (a.1 : ℤ)) (leff_sound (r := true) h0)
        rw [hh] at this
        rw [h.2]; exact this

theorem tbl_sound (pins : List (List Entry)) (hp : ∀ l ∈ pins, StD 9 4 l) (tbl : List (List Entry))
    (hd : ∀ l ∈ tbl, ∃ l0 ∈ pins, derivedB l0 l = true) : ∀ l ∈ tbl, StD 9 4 l := by
  intro l hl
  obtain ⟨l0, h0, h⟩ := hd l hl
  exact derivedB_sound (hp l0 h0) h

end Delta5.Plan.K5

#print axioms Delta5.Plan.K5.tbl_sound
