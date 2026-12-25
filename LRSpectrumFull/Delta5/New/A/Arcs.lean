import LRSpectrumFull.Delta5.New.A.Basic

/-!
# New.A.Arcs: free runners at δ = 1/9 (WOW_B/PROOFS.md sec. 0)

A free runner `(p, θ)` (period `p > 0`, phase `θ`) is bad on the open arcs `(θ + k p - p/9, θ + k p + p/9)`.
`IsArc p θ L` says `L` is the left end of one of them. Everything below reduces to the trichotomy
`arc_tri` (two arcs of one runner coincide or are `≥ p` apart) and linear arithmetic.

* `one_runner`  : (F1) a closed interval covered by one runner lies inside one arc.
* `not_bad_left`, `not_bad_right` : the closed gaps next to an arc are not covered by that runner.
-/

namespace Delta5.New.A

/-- `y` is bad for the free runner `(p, θ)` (level `1/9`). -/
def Bad (p θ y : ℝ) : Prop := ∃ k : ℤ, |y - θ - k * p| < p / 9

/-- `L` is the left endpoint of an arc of `(p, θ)`. -/
def IsArc (p θ L : ℝ) : Prop := ∃ k : ℤ, L = θ + k * p - p / 9

lemma bad_iff {p θ y : ℝ} : Bad p θ y ↔ ∃ L, IsArc p θ L ∧ L < y ∧ y < L + 2 * p / 9 := by
  constructor
  · rintro ⟨k, hk⟩
    rw [abs_lt] at hk
    exact ⟨θ + k * p - p / 9, ⟨k, rfl⟩, by linarith, by linarith⟩
  · rintro ⟨L, ⟨k, rfl⟩, h1, h2⟩
    exact ⟨k, by rw [abs_lt]; constructor <;> linarith⟩

lemma arc_tri {p θ L L' : ℝ} (hp : 0 < p) (h : IsArc p θ L) (h' : IsArc p θ L') :
    L = L' ∨ L + p ≤ L' ∨ L' + p ≤ L := by
  obtain ⟨k, rfl⟩ := h
  obtain ⟨k', rfl⟩ := h'
  rcases lt_trichotomy k k' with hk | hk | hk
  · right; left
    have : (k : ℝ) + 1 ≤ k' := by exact_mod_cast (show k + 1 ≤ k' by omega)
    nlinarith
  · left; rw [hk]
  · right; right
    have : (k' : ℝ) + 1 ≤ k := by exact_mod_cast (show k' + 1 ≤ k by omega)
    nlinarith

/-- (F1) -/
lemma one_runner {p θ u w : ℝ} (hp : 0 < p) (huw : u ≤ w) (h : ∀ y, u ≤ y → y ≤ w → Bad p θ y) :
    ∃ L, IsArc p θ L ∧ L < u ∧ w < L + 2 * p / 9 := by
  obtain ⟨L, hL, h1, h2⟩ := bad_iff.1 (h u le_rfl huw)
  refine ⟨L, hL, h1, ?_⟩
  by_contra hc
  push_neg at hc
  obtain ⟨L', hL', h3, h4⟩ := bad_iff.1 (h (L + 2 * p / 9) (by linarith) hc)
  rcases arc_tri hp hL hL' with e | e | e
  · rw [← e] at h4; linarith
  · linarith
  · linarith

lemma not_bad_left {p θ L y : ℝ} (hp : 0 < p) (hL : IsArc p θ L) (h1 : L - 7 * p / 9 ≤ y) (h2 : y ≤ L) :
    ¬ Bad p θ y := by
  intro hb
  obtain ⟨L', hL', h3, h4⟩ := bad_iff.1 hb
  rcases arc_tri hp hL hL' with e | e | e
  · rw [← e] at h3; linarith
  · linarith
  · linarith

lemma not_bad_right {p θ L y : ℝ} (hp : 0 < p) (hL : IsArc p θ L) (h1 : L + 2 * p / 9 ≤ y)
    (h2 : y ≤ L + p) : ¬ Bad p θ y := by
  intro hb
  obtain ⟨L', hL', h3, h4⟩ := bad_iff.1 hb
  rcases arc_tri hp hL hL' with e | e | e
  · rw [← e] at h4; linarith
  · linarith
  · linarith

end Delta5.New.A
