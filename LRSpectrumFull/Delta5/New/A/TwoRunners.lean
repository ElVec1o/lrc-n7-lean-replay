import LRSpectrumFull.Delta5.New.A.Arcs

/-!
# New.A.TwoRunners: Lemma 1 of WOW_B/PROOFS.md (two free runners), interval form

Runners `P = (p, θ)` and `Q = (q, φ)`, `0 < q ≤ p`. A closed interval `[u, w]` covered by `B_P ∪ B_Q` is
* (type 3) inside one `Q`-arc `G`, or
* (type 2) meets exactly one `P`-arc `B` (left end `B`, length `2p/9`); left of `B` it is either empty
  (`B < u`) or inside one `Q`-arc ("left protrusion"); the same on the right; and if both protrusions occur
  then `7 q < 2 p`.
`two_bound`: `w - u < 4 p / 9` (Lemma 1(iv)).
-/

namespace Delta5.New.A

theorem two_struct {p θ q φ u w : ℝ} (hq : 0 < q) (hqp : q ≤ p) (huw : u ≤ w)
    (hcov : ∀ y, u ≤ y → y ≤ w → Bad p θ y ∨ Bad q φ y) :
    (∃ G, IsArc q φ G ∧ G < u ∧ w < G + 2 * q / 9) ∨
    (∃ B, IsArc p θ B ∧ u < B + 2 * p / 9 ∧ B < w ∧
      (B < u ∨ (u ≤ B ∧ ∃ G, IsArc q φ G ∧ G < u ∧ B < G + 2 * q / 9)) ∧
      (w < B + 2 * p / 9 ∨ (B + 2 * p / 9 ≤ w ∧ ∃ G, IsArc q φ G ∧ G < B + 2 * p / 9 ∧ w < G + 2 * q / 9)) ∧
      (u ≤ B → B + 2 * p / 9 ≤ w → 7 * q < 2 * p)) := by
  have hp : 0 < p := lt_of_lt_of_le hq hqp
  by_cases hP : ∃ y, u ≤ y ∧ y ≤ w ∧ Bad p θ y
  · obtain ⟨y, hy1, hy2, hb⟩ := hP
    obtain ⟨B, hB, hB1, hB2⟩ := bad_iff.1 hb
    right
    have hleft : B < u ∨ (u ≤ B ∧ ∃ G, IsArc q φ G ∧ G < u ∧ B < G + 2 * q / 9) := by
      rcases lt_or_ge B u with h | h
      · exact Or.inl h
      · right
        refine ⟨h, ?_⟩
        have hu' : B - 7 * p / 9 < u := by
          by_contra hc
          push_neg at hc
          obtain ⟨G, _, hG1, hG2⟩ := one_runner hq (by linarith : B - 7 * p / 9 ≤ B)
            (fun z hz1 hz2 => (hcov z (by linarith) (by linarith)).resolve_left
              (not_bad_left hp hB hz1 hz2))
          linarith
        exact one_runner hq h (fun z hz1 hz2 => (hcov z hz1 (by linarith)).resolve_left
          (not_bad_left hp hB (by linarith) hz2))
    have hright : w < B + 2 * p / 9 ∨
        (B + 2 * p / 9 ≤ w ∧ ∃ G, IsArc q φ G ∧ G < B + 2 * p / 9 ∧ w < G + 2 * q / 9) := by
      rcases lt_or_ge w (B + 2 * p / 9) with h | h
      · exact Or.inl h
      · right
        refine ⟨h, ?_⟩
        have hw' : w < B + p := by
          by_contra hc
          push_neg at hc
          obtain ⟨G, _, hG1, hG2⟩ := one_runner hq (by linarith : B + 2 * p / 9 ≤ B + p)
            (fun z hz1 hz2 => (hcov z (by linarith) (by linarith)).resolve_left
              (not_bad_right hp hB hz1 hz2))
          linarith
        exact one_runner hq h (fun z hz1 hz2 => (hcov z (by linarith) hz2).resolve_left
          (not_bad_right hp hB hz1 (by linarith)))
    refine ⟨B, hB, by linarith, by linarith, hleft, hright, fun h1 h2 => ?_⟩
    rcases hleft with hl | ⟨_, G1, hG1, hG1a, hG1b⟩
    · linarith
    rcases hright with hr | ⟨_, G2, hG2, hG2a, hG2b⟩
    · linarith
    rcases arc_tri hq hG1 hG2 with e | e | e
    · rw [← e] at hG2b; linarith
    · linarith
    · linarith
  · left
    exact one_runner hq huw (fun z hz1 hz2 =>
      (hcov z hz1 hz2).resolve_left (fun hb => hP ⟨z, hz1, hz2, hb⟩))

/-- Lemma 1(iv): `|W| < 4p/9`. -/
theorem two_bound {p θ q φ u w : ℝ} (hq : 0 < q) (hqp : q ≤ p) (huw : u ≤ w)
    (hcov : ∀ y, u ≤ y → y ≤ w → Bad p θ y ∨ Bad q φ y) : w - u < 4 * p / 9 := by
  rcases two_struct hq hqp huw hcov with ⟨G, _, h1, h2⟩ | ⟨B, _, h1, h2, hl, hr, hboth⟩
  · linarith
  · rcases hl with hl | ⟨hl0, G1, _, hG1a, hG1b⟩ <;>
      rcases hr with hr | ⟨hr0, G2, _, hG2a, hG2b⟩
    · linarith
    · linarith
    · linarith
    · have := hboth hl0 hr0
      linarith

end Delta5.New.A
