import LRSpectrumFull.Delta5.New.A.Three

/-!
# New.A.ThreeFree: Theorem 1 of WOW_B in unsorted form, and its sharpness (Proposition 4(a))

* `three_free`  : for ANY three free runners with periods in `(0, 1]`, every closed interval of length
                  `≥ 44/63` contains a point bad for none of them.
* `three_sharp` : for every `0 < η ≤ 1/100` the configuration periods `1, 1, 4/7 - 27η/7` (the extremal
                  example of the Remark in WOW_B sec. 2) covers the closed interval
                  `[20η/7 - 8/63, 4/7 - 27η/7]`, of length `44/63 - 47η/7`. Hence `L_3 = 44/63` exactly.
-/

namespace Delta5.New.A

lemma fin3_perm : ∀ i j k l : Fin 3, i ≠ j → j ≠ k → i ≠ k → l = i ∨ l = j ∨ l = k := by decide

/-- **Theorem 1 (WOW_B), unsorted.** -/
theorem three_free (p θ : Fin 3 → ℝ) (hp : ∀ i, 0 < p i) (hp1 : ∀ i, p i ≤ 1) {a b : ℝ}
    (hab : 44 / 63 ≤ b - a) : ∃ y, a ≤ y ∧ y ≤ b ∧ ∀ i, ¬ Bad (p i) (θ i) y := by
  by_contra hc
  push_neg at hc
  have hab' : a ≤ b := by linarith
  have key : ∀ i j k : Fin 3, i ≠ j → j ≠ k → i ≠ k → p k ≤ p j → p j ≤ p i → False := by
    intro i j k hij hjk hik h1 h2
    have := three_sorted (hp k) h1 h2 (hp1 i) hab' (fun y hy1 hy2 => by
      obtain ⟨l, hl⟩ := hc y hy1 hy2
      rcases fin3_perm i j k l hij hjk hik with rfl | rfl | rfl
      · exact Or.inl hl
      · exact Or.inr (Or.inl hl)
      · exact Or.inr (Or.inr hl))
    linarith
  rcases le_total (p 0) (p 1) with h01 | h01 <;> rcases le_total (p 1) (p 2) with h12 | h12 <;>
    rcases le_total (p 0) (p 2) with h02 | h02
  · exact key 2 1 0 (by decide) (by decide) (by decide) h01 h12
  · exact key 2 1 0 (by decide) (by decide) (by decide) h01 h12
  · exact key 1 2 0 (by decide) (by decide) (by decide) h02 h12
  · exact key 1 0 2 (by decide) (by decide) (by decide) h02 h01
  · exact key 2 0 1 (by decide) (by decide) (by decide) h01 h02
  · exact key 0 2 1 (by decide) (by decide) (by decide) h12 h02
  · exact key 0 1 2 (by decide) (by decide) (by decide) h12 h01
  · exact key 0 1 2 (by decide) (by decide) (by decide) h12 h01

/-- **Sharpness of 44/63** (WOW_B Proposition 4(a), extremal example with overlaps `η`). Runner 1: period 1,
phase 1/9 (arc `(0, 2/9)`); runner 2: period 1, phase `1/3 - η` (arc `(2/9 - η, 4/9 - η)`); runner 3: period
`p3 = 4/7 - 27η/7`, phase `η - p3/9` (arcs `(η - 2p3/9, η)` and `(4/9 - 2η, η + p3)`). -/
theorem three_sharp (η : ℝ) (hη : 0 < η) (hη2 : η ≤ 1 / 100) :
    let p3 := 4 / 7 - 27 * η / 7
    (0 < p3 ∧ p3 ≤ 1) ∧
    (4 / 7 - 27 * η / 7) - (20 * η / 7 - 8 / 63) = 44 / 63 - 47 * η / 7 ∧
    ∀ y, 20 * η / 7 - 8 / 63 ≤ y → y ≤ 4 / 7 - 27 * η / 7 →
      Bad 1 (1 / 9) y ∨ Bad 1 (1 / 3 - η) y ∨ Bad p3 (η - p3 / 9) y := by
  intro p3
  refine ⟨⟨by simp only [p3]; linarith, by simp only [p3]; linarith⟩, by ring, fun y hy1 hy2 => ?_⟩
  simp only [p3] at *
  rcases lt_or_ge y η with h1 | h1
  · right; right
    refine ⟨0, ?_⟩
    rw [abs_lt]; push_cast; constructor <;> linarith
  rcases lt_or_ge y (2 / 9 - η / 2) with h2 | h2
  · left
    refine ⟨0, ?_⟩
    rw [abs_lt]; push_cast; constructor <;> linarith
  rcases lt_or_ge y (4 / 9 - 3 * η / 2) with h3 | h3
  · right; left
    refine ⟨0, ?_⟩
    rw [abs_lt]; push_cast; constructor <;> linarith
  · right; right
    refine ⟨1, ?_⟩
    rw [abs_lt]; push_cast; constructor <;> linarith

end Delta5.New.A
