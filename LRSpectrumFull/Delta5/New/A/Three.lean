import LRSpectrumFull.Delta5.New.A.TwoRunners

/-!
# New.A.Three: Theorem 1 of WOW_B/PROOFS.md (three free runners cover less than 44/63)

`three_sorted`: periods `0 < p3 ≤ p2 ≤ p1 ≤ 1`; a closed interval `[a, b]` covered by the three bad sets has
`b - a < 44/63`. Proof: as in the paper (Steps 1-3, Cases A, B0-B4 and mirrors, C1-C3), with the components
`W_L, W_R` replaced by the closed pieces `[a, e]`, `[e + 2p1/9, b]` left and right of the unique runner-1 arc
`(e, e + 2p1/9)` meeting `[a, b]`; each piece is analysed by `two_struct` (runners 2, 3).
-/

namespace Delta5.New.A

theorem three_sorted {p1 θ1 p2 θ2 p3 θ3 a b : ℝ} (hp3 : 0 < p3) (h32 : p3 ≤ p2) (h21 : p2 ≤ p1)
    (h1 : p1 ≤ 1) (hab : a ≤ b)
    (hcov : ∀ y, a ≤ y → y ≤ b → Bad p1 θ1 y ∨ Bad p2 θ2 y ∨ Bad p3 θ3 y) : b - a < 44 / 63 := by
  have hp2 : 0 < p2 := lt_of_lt_of_le hp3 h32
  have hp1 : 0 < p1 := lt_of_lt_of_le hp2 h21
  by_cases hB1 : ∃ y, a ≤ y ∧ y ≤ b ∧ Bad p1 θ1 y
  swap
  · have := two_bound hp3 h32 hab (fun z hz1 hz2 =>
      (hcov z hz1 hz2).resolve_left (fun hb => hB1 ⟨z, hz1, hz2, hb⟩))
    linarith
  obtain ⟨y, hy1, hy2, hb⟩ := hB1
  obtain ⟨e, he, he1, he2⟩ := bad_iff.1 hb
  -- points of [a,b] next to the arc (e, e + 2p1/9) are covered by runners 2 and 3
  have c23 : ∀ z, a ≤ z → z ≤ b → ¬ Bad p1 θ1 z → Bad p2 θ2 z ∨ Bad p3 θ3 z :=
    fun z hz1 hz2 hn => (hcov z hz1 hz2).resolve_left hn
  have ha : e - 7 * p1 / 9 < a := by
    by_contra hc
    push_neg at hc
    have := two_bound hp3 h32 (by linarith : e - 7 * p1 / 9 ≤ e) (fun z hz1 hz2 =>
      c23 z (by linarith) (by linarith) (not_bad_left hp1 he hz1 hz2))
    linarith
  have hb' : b < e + p1 := by
    by_contra hc
    push_neg at hc
    have := two_bound hp3 h32 (by linarith : e + 2 * p1 / 9 ≤ e + p1) (fun z hz1 hz2 =>
      c23 z (by linarith) (by linarith) (not_bad_right hp1 he hz1 hz2))
    linarith
  have covL : a ≤ e → ∀ z, a ≤ z → z ≤ e → Bad p2 θ2 z ∨ Bad p3 θ3 z := fun hae z hz1 hz2 =>
    c23 z hz1 (by linarith) (not_bad_left hp1 he (by linarith) hz2)
  have covR : e + 2 * p1 / 9 ≤ b → ∀ z, e + 2 * p1 / 9 ≤ z → z ≤ b → Bad p2 θ2 z ∨ Bad p3 θ3 z :=
    fun hbe z hz1 hz2 => c23 z (by linarith) hz2 (not_bad_right hp1 he hz1 (by linarith))
  rcases le_or_gt a e with hae | hae <;> rcases le_or_gt (e + 2 * p1 / 9) b with hbe | hbe
  rotate_left
  · -- left piece only
    have := two_bound hp3 h32 hae (covL hae)
    linarith
  · -- right piece only
    have := two_bound hp3 h32 hbe (covR hbe)
    linarith
  · -- inside the arc
    linarith
  -- main case: both pieces
  have SL := two_struct hp3 h32 hae (covL hae)
  have SR := two_struct hp3 h32 hbe (covR hbe)
  rcases SL with ⟨G1, hG1, hG1a, hG1b⟩ | ⟨BL, hBL, hBL1, hBL2, hLl, hLr, hLboth⟩ <;>
    rcases SR with ⟨G2, hG2, hG2a, hG2b⟩ | ⟨BR, hBR, hBR1, hBR2, hRl, hRr, hRboth⟩
  · -- Case A
    linarith
  · -- Case B (right piece of type 2)
    rcases hRl with hRl | ⟨hRl0, Ga, hGa, hGa1, hGa2⟩ <;>
      rcases hRr with hRr | ⟨hRr0, Gb, hGb, hGb1, hGb2⟩
    · linarith
    · -- B4
      rcases arc_tri hp3 hG1 hGb with h | h | h
      · rw [← h] at hGb2; linarith
      · linarith
      · linarith
    · -- B3
      rcases arc_tri hp3 hG1 hGa with h | h | h
      · rw [← h] at hGa2; linarith
      · linarith
      · linarith
    · -- B1
      have := hRboth hRl0 hRr0
      linarith
  · -- Case B mirrored (left piece of type 2)
    rcases hLl with hLl | ⟨hLl0, Ga, hGa, hGa1, hGa2⟩ <;>
      rcases hLr with hLr | ⟨hLr0, Gb, hGb, hGb1, hGb2⟩
    · linarith
    · -- mirror of B3
      rcases arc_tri hp3 hGb hG2 with h | h | h
      · rw [← h] at hG2b; linarith
      · linarith
      · linarith
    · -- mirror of B4
      rcases arc_tri hp3 hGa hG2 with h | h | h
      · rw [← h] at hG2b; linarith
      · linarith
      · linarith
    · -- mirror of B1
      have := hLboth hLl0 hLr0
      linarith
  · -- Case C: both pieces of type 2
    have hA : BL - 2 * p3 / 9 < a := by
      rcases hLl with h | ⟨_, G, _, h1, h2⟩ <;> linarith
    have hB : b < BR + 2 * p2 / 9 + 2 * p3 / 9 := by
      rcases hRr with h | ⟨_, G, _, h1, h2⟩ <;> linarith
    rcases arc_tri hp2 hBL hBR with h | h | h
    · -- one runner-2 arc for both pieces
      rw [← h] at hB; linarith
    · rcases hLr with hLr | ⟨hLr0, Gb, hGb, hGb1, hGb2⟩ <;>
        rcases hRl with hRl | ⟨hRl0, Ga, hGa, hGa1, hGa2⟩
      · -- C1
        linarith
      · -- C2
        linarith
      · -- C2 mirrored
        linarith
      · -- C3
        rcases arc_tri hp3 hGb hGa with h' | h' | h'
        · rw [← h'] at hGa2; linarith
        · linarith
        · linarith
    · linarith

end Delta5.New.A
