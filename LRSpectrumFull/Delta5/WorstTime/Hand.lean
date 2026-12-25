/-
  WorstTime/Hand: hand lemmas shared by d = 3 and d = 4: next-good points, the two-family lemma,
  margins, generalised 2a/2b.
-/
import LRSpectrumFull.Delta5.WorstTime.Basic

open LonelyTime

namespace Delta5.WorstTime

theorem good_add_int {δ u : ℝ} (h : Good δ u) (m : ℤ) : Good δ (u + m) := by
  obtain ⟨n, h1, h2⟩ := icc_of_good h
  exact good_of_icc (n + m) (by push_cast; linarith) (by push_cast; linarith)

theorem good_ge {δ t : ℝ} (hδ : 0 ≤ δ) (h : Good δ t) (h0 : 0 ≤ t) : δ ≤ t := by
  obtain ⟨n, h1, h2⟩ := icc_of_good h
  rcases le_or_gt n (-1) with hn | hn
  · have : (n : ℝ) ≤ -1 := by exact_mod_cast hn
    linarith
  · have : (0 : ℝ) ≤ n := by exact_mod_cast (by omega : (0 : ℤ) ≤ n)
    linarith

/-- Next good point: the least good point `≥ p` (or `p` itself), as a quai start or `p`. -/
theorem exists_next_good {δ : ℝ} (h0 : 0 < δ) (h2 : 2 * δ ≤ 1) {w : ℝ} (hw : 0 < w) (p : ℝ) :
    ∃ p' : ℝ, ∃ n : ℤ, p ≤ p' ∧ p' < p + 2 * δ / w ∧ (n : ℝ) + δ ≤ p' * w ∧ p' * w ≤ n + 1 - δ ∧
      (p' = p ∨ p' * w = n + δ) := by
  have hf := Int.floor_le (p * w)
  have hf1 := Int.lt_floor_add_one (p * w)
  have key : ∀ u : ℝ, p * w ≤ u → u < p * w + 2 * δ → ∀ n : ℤ, (n : ℝ) + δ ≤ u → u ≤ n + 1 - δ →
      (u = p * w ∨ u = n + δ) → ∃ p' : ℝ, ∃ n : ℤ, p ≤ p' ∧ p' < p + 2 * δ / w ∧ (n : ℝ) + δ ≤ p' * w ∧
        p' * w ≤ n + 1 - δ ∧ (p' = p ∨ p' * w = n + δ) := by
    intro u hu1 hu2 n hn1 hn2 hn3
    refine ⟨u / w, n, ?_, ?_, ?_, ?_, ?_⟩
    · rw [le_div_iff₀ hw]; exact hu1
    · rw [div_lt_iff₀ hw]
      have : (p + 2 * δ / w) * w = p * w + 2 * δ := by field_simp
      rw [this]; exact hu2
    · rwa [div_mul_cancel₀ _ hw.ne']
    · rwa [div_mul_cancel₀ _ hw.ne']
    · rcases hn3 with h | h
      · left; rw [h]; field_simp
      · right; rwa [div_mul_cancel₀ _ hw.ne']
  by_cases h1 : p * w < ⌊p * w⌋ + δ
  · exact key (⌊p * w⌋ + δ) (by linarith) (by linarith) ⌊p * w⌋ (by linarith) (by linarith) (Or.inr rfl)
  · by_cases h3 : (⌊p * w⌋ : ℝ) + 1 - δ < p * w
    · refine key (⌊p * w⌋ + 1 + δ) (by linarith) (by linarith) (⌊p * w⌋ + 1) ?_ ?_ (Or.inr ?_) <;>
        push_cast <;> linarith
    · exact key (p * w) (le_refl _) (by linarith) ⌊p * w⌋ (by linarith) (by linarith) (Or.inl rfl)

/-- Two families: slow `ws ≤ wf`.  A closed interval `[q, q+Λ]` with
`Λ ≥ 2δ(1/ws + 2/wf)`, or `Λ ≥ 2δ(1/ws + 1/wf)` when `2δ/ws ≤ (1-2δ)/wf`, contains a time good for both. -/
theorem two_family {δ : ℝ} (h0 : 0 < δ) (h4 : 4 * δ ≤ 1) {ws wf : ℝ} (hs : 0 < ws) (hsf : ws ≤ wf)
    (q Λ : ℝ)
    (hΛ : 2 * δ * (1 / ws + 2 / wf) ≤ Λ ∨
      (2 * δ / ws ≤ (1 - 2 * δ) / wf ∧ 2 * δ * (1 / ws + 1 / wf) ≤ Λ)) :
    ∃ t, q ≤ t ∧ t ≤ q + Λ ∧ Good δ (t * ws) ∧ Good δ (t * wf) := by
  have hf : 0 < wf := lt_of_lt_of_le hs hsf
  have h2 : 2 * δ ≤ 1 := by linarith
  have hfs : 2 * δ / wf ≤ 2 * δ / ws := div_le_div_of_nonneg_left (by linarith) hs hsf
  have e1 : 2 * δ * (1 / ws + 1 / wf) = 2 * δ / ws + 2 * δ / wf := by ring
  have e2 : 2 * δ * (1 / ws + 2 / wf) = 2 * δ / ws + 2 * (2 * δ / wf) := by ring
  have hp1 : 0 < 2 * δ / ws := by positivity
  have hp2 : 0 < 2 * δ / wf := by positivity
  -- fast moves stay inside a slow quai
  have fast_in_slow : ∀ (a : ℝ) (n : ℤ), a * ws = n + δ → ∀ b : ℝ, a ≤ b → b < a + 2 * δ / wf → Good δ (b * ws) := by
    intro a n ha b hb1 hb2
    refine good_of_icc n ?_ ?_
    · have : a * ws ≤ b * ws := mul_le_mul_of_nonneg_right hb1 hs.le
      linarith
    · have : b * ws < (a + 2 * δ / wf) * ws := mul_lt_mul_of_pos_right hb2 hs
      have h3 : 2 * δ / wf * ws ≤ 2 * δ := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hf]; nlinarith
      nlinarith
  have hΛ0 : 0 ≤ Λ := by
    have hpos : 0 < 2 * δ * (1 / ws + 1 / wf) := by positivity
    have : 2 * δ * (1 / ws + 1 / wf) ≤ 2 * δ * (1 / ws + 2 / wf) := by
      apply mul_le_mul_of_nonneg_left _ (by linarith)
      have : 0 < 1 / wf := by positivity
      linarith [show 2 / wf = 2 * (1 / wf) by ring]
    rcases hΛ with h | ⟨_, h⟩ <;> linarith
  by_cases hqs : Good δ (q * ws)
  · by_cases hqf : Good δ (q * wf)
    · exact ⟨q, le_refl _, by linarith, hqs, hqf⟩
    · -- q is slow-good, fast-bad
      obtain ⟨b1, n1, hb1, hb1', hb1q1, hb1q2, hb1c⟩ := exists_next_good h0 h2 hf q
      have hb1ne : b1 ≠ q := by
        rintro rfl; exact hqf (good_of_icc n1 hb1q1 hb1q2)
      have hb1st : b1 * wf = n1 + δ := hb1c.resolve_left hb1ne
      by_cases hcap : 2 * δ / ws ≤ (1 - 2 * δ) / wf
      · obtain ⟨b2, n2, hb2, hb2', hb2q1, hb2q2, hb2c⟩ := exists_next_good h0 h2 hs b1
        have hfg : Good δ (b2 * wf) := by
          refine good_of_icc n1 ?_ ?_
          · have : b1 * wf ≤ b2 * wf := mul_le_mul_of_nonneg_right hb2 hf.le
            linarith
          · have h5 : b2 - b1 < (1 - 2 * δ) / wf := lt_of_lt_of_le (by linarith) hcap
            have h6 : (b2 - b1) * wf < 1 - 2 * δ := by rwa [lt_div_iff₀ hf] at h5
            nlinarith
        have hT : 2 * δ * (1 / ws + 1 / wf) ≤ Λ := by
          rcases hΛ with h | ⟨_, h⟩
          · have : 2 * δ * (1 / ws + 1 / wf) ≤ 2 * δ * (1 / ws + 2 / wf) := by
              apply mul_le_mul_of_nonneg_left _ (by linarith)
              have : 0 < 1 / wf := by positivity
              linarith [show 2 / wf = 2 * (1 / wf) by ring]
            linarith
          · exact h
        exact ⟨b2, by linarith, by linarith, good_of_icc n2 hb2q1 hb2q2, hfg⟩
      · -- no cap: use the (f, s, f) chain
        have hΛ2 : 2 * δ * (1 / ws + 2 / wf) ≤ Λ := by
          rcases hΛ with h | ⟨h, _⟩
          · exact h
          · exact absurd h hcap
        obtain ⟨b2, n2, hb2, hb2', hb2q1, hb2q2, hb2c⟩ := exists_next_good h0 h2 hs b1
        rcases hb2c with hb2e | hb2e
        · -- b2 = b1: both good
          subst hb2e
          exact ⟨b2, by linarith, by linarith, good_of_icc n2 hb2q1 hb2q2, good_of_icc n1 (by linarith) (by linarith)⟩
        · obtain ⟨b3, n3, hb3, hb3', hb3q1, hb3q2, hb3c⟩ := exists_next_good h0 h2 hf b2
          refine ⟨b3, by linarith, by linarith, ?_, good_of_icc n3 hb3q1 hb3q2⟩
          exact fast_in_slow b2 n2 hb2e b3 hb3 hb3'
  · -- q is slow-bad
    obtain ⟨a1, n1, ha1, ha1', ha1q1, ha1q2, ha1c⟩ := exists_next_good h0 h2 hs q
    have hane : a1 ≠ q := by
      rintro rfl; exact hqs (good_of_icc n1 ha1q1 ha1q2)
    have hast : a1 * ws = n1 + δ := ha1c.resolve_left hane
    obtain ⟨a2, n2, ha2, ha2', ha2q1, ha2q2, ha2c⟩ := exists_next_good h0 h2 hf a1
    have hT : 2 * δ * (1 / ws + 1 / wf) ≤ Λ := by
      rcases hΛ with h | ⟨_, h⟩
      · have : 2 * δ * (1 / ws + 1 / wf) ≤ 2 * δ * (1 / ws + 2 / wf) := by
          apply mul_le_mul_of_nonneg_left _ (by linarith)
          have : 0 < 1 / wf := by positivity
          linarith [show 2 / wf = 2 * (1 / wf) by ring]
        linarith
      · exact h
    exact ⟨a2, by linarith, by linarith, fast_in_slow a1 n1 hast a2 ha2 ha2', good_of_icc n2 ha2q1 ha2q2⟩

end Delta5.WorstTime
