/-
  WorstTime/T4Cond: `T_4(1/6) = 95/66`, CONDITIONAL on Rifford's Proposition 6 (route 2 of WOW_3).

  The hypothesis `RiffordProp6` is stated from Rifford, "The covering form of the Lonely Runner
  Conjecture", arXiv:2111.13688v2, Section 4.1, Proposition 6:
    `S^4 \ P ⊂ K_4(δ_4) / K_0`,  δ_4 = 1/6, K_0 = [1/6, 5/6], K(δ) = ⋃_k (k + [δ, 1-δ]),
  `S^4 = {1 ≤ z_1 ≤ z_2 ≤ z_3 ≤ z_4}` and
    `P = {5 z_1 ≤ 47, 2 z_2 ≤ 5 z_1, z_2 z_3 + z_1 z_3 ≤ 8 z_1 z_2, z_3 z_4 + z_2 z_4 ≤ 10 z_2 z_3}`.
  `z ∈ K_4(δ)/K_0` means: some `λ ∈ K_0` has `λ z_i ∈ K(δ)` for all `i`.  This hypothesis is NOT proved here;
  it is a computer-assisted proposition of Rifford's paper.  The compact set `P` is covered with horizon 95/66
  by the penc zone certificate (10,603 nodes, PencP0/PencP1/PencAsm), and the lower bound is `T4Lower.lower`.
-/
import LRSpectrumFull.Delta5.WorstTime.PencAsm
import LRSpectrumFull.Delta5.WorstTime.T4Lower

open LonelyTime

namespace Delta5.WorstTime.T4Cond

/-- Rifford, arXiv:2111.13688v2, Proposition 6, written for `z = (z_1, .., z_4)` as `Fin 4 → ℝ` (0-indexed). -/
def RiffordProp6 : Prop :=
  ∀ z : Fin 4 → ℝ, 1 ≤ z 0 → Monotone z →
    ¬ (5 * z 0 ≤ 47 ∧ 2 * z 1 ≤ 5 * z 0 ∧ z 1 * z 2 + z 0 * z 2 ≤ 8 * z 0 * z 1 ∧
        z 2 * z 3 + z 1 * z 3 ≤ 10 * z 1 * z 2) →
    ∃ t : ℝ, 1 / 6 ≤ t ∧ t ≤ 1 - 1 / 6 ∧ ∀ i, ∃ k : ℕ, (k : ℝ) + 1 / 6 ≤ t * z i ∧ t * z i ≤ k + 1 - 1 / 6

theorem lonelyAt_four {δ : ℝ} {z : Fin 4 → ℝ} {t : ℝ} (h0 : Good δ t) (h1 : Good δ (t * z 0))
    (h2 : Good δ (t * z 1)) (h3 : Good δ (t * z 2)) (h4 : Good δ (t * z 3)) : LonelyAt δ z t :=
  ⟨h0, fun i => by fin_cases i; exacts [h1, h2, h3, h4]⟩

theorem zonePenc (a b c d : ℝ) (h1 : 1 ≤ a) (h2 : a ≤ 47 / 5) (h3 : a ≤ b) (h4 : b ≤ 5 / 2 * a) (h5 : b ≤ c)
    (h6 : c ≤ 4 * b) (h7 : c ≤ 40 / 7 * a) (h8 : c ≤ d) (h9 : d ≤ 5 * c) (h10 : d ≤ 8 * b) :
    ∃ t, 0 ≤ t ∧ t ≤ 95 / 66 ∧ Good (1 / 6) t ∧ Good (1 / 6) (t * a) ∧ Good (1 / 6) (t * b) ∧
      Good (1 / 6) (t * c) ∧ Good (1 / 6) (t * d) := by
  let z : Fin 4 → ℝ := ![a, b, c, d]
  have hz : ∀ i, 1 ≤ z i := by intro i; fin_cases i <;> simp [z] <;> linarith
  have hreg : ∀ k ∈ Penc.pr.reg, k.i < Penc.pr.n ∧ k.j < Penc.pr.n ∧ 0 < k.q ∧
      Zone.extZ Penc.pr.d z k.i * k.q ≤ k.p * Zone.extZ Penc.pr.d z k.j := by
    intro k hk
    have e1 : Zone.extZ 4 z 1 = a := by simp [Zone.extZ, z]
    have e2 : Zone.extZ 4 z 2 = b := by simp [Zone.extZ, z]
    have e3 : Zone.extZ 4 z 3 = c := by simp [Zone.extZ, z]
    have e4 : Zone.extZ 4 z 4 = d := by simp [Zone.extZ, z]
    have e0 : Zone.extZ 4 z 0 = 1 := by simp [Zone.extZ]
    simp only [Penc.pr, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [Penc.pr, Zone.Params.n, e0, e1, e2, e3, e4] <;>
      refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩ <;> push_cast <;> linarith
  obtain ⟨t, h0, h1', hl⟩ := Zone.check_sound_Q Penc.pr Penc.pr_ok 1000 Penc.G.top z hz hreg
  have e1 : (((Penc.pr.P : ℕ) : ℝ) / (Penc.pr.D : ℕ)) = 1 / 6 := by norm_num [Penc.pr]
  have e2 : (((Penc.pr.hn : ℕ) : ℝ) / (Penc.pr.hd : ℕ)) = 95 / 66 := by norm_num [Penc.pr]
  rw [e1] at hl
  rw [e2] at h1'
  have hl' : LonelyAt (1 / 6) z t := hl
  exact ⟨t, h0, h1', hl'.1, hl'.2 0, hl'.2 1, hl'.2 2, hl'.2 3⟩

theorem sorted_d4 (h6 : RiffordProp6) (z : Fin 4 → ℝ) (hm : Monotone z) (hz : ∀ i, 1 ≤ z i) :
    ∃ t, 0 ≤ t ∧ t ≤ 95 / 66 ∧ LonelyAt (1 / 6) z t := by
  have hab : z 0 ≤ z 1 := hm (by decide)
  have hbc : z 1 ≤ z 2 := hm (by decide)
  have hcd : z 2 ≤ z 3 := hm (by decide)
  have ha := hz 0
  by_cases hP : 5 * z 0 ≤ 47 ∧ 2 * z 1 ≤ 5 * z 0 ∧ z 1 * z 2 + z 0 * z 2 ≤ 8 * z 0 * z 1 ∧
      z 2 * z 3 + z 1 * z 3 ≤ 10 * z 1 * z 2
  · obtain ⟨hp1, hp2, hp3, hp4⟩ := hP
    have ha0 : 0 < z 0 := by linarith
    have hb0 : 0 < z 1 := by linarith
    have hc0 : 0 < z 2 := by linarith
    have hc4 : z 2 ≤ 4 * z 1 := by
      have : z 2 * (z 0 + z 1) ≤ (4 * z 1) * (z 0 + z 1) := by nlinarith
      exact le_of_mul_le_mul_right this (by linarith)
    have hc7 : z 2 ≤ 40 / 7 * z 0 := by
      have : z 2 * (z 0 + z 1) ≤ (40 / 7 * z 0) * (z 0 + z 1) := by nlinarith
      exact le_of_mul_le_mul_right this (by linarith)
    have hd5 : z 3 ≤ 5 * z 2 := by
      have : z 3 * (z 1 + z 2) ≤ (5 * z 2) * (z 1 + z 2) := by nlinarith
      exact le_of_mul_le_mul_right this (by linarith)
    have hd8 : z 3 ≤ 8 * z 1 := by
      have : z 3 * (z 1 + z 2) ≤ (8 * z 1) * (z 1 + z 2) := by nlinarith
      exact le_of_mul_le_mul_right this (by linarith)
    obtain ⟨t, h0, h1, g0, g1, g2, g3, g4⟩ := zonePenc (z 0) (z 1) (z 2) (z 3) ha (by linarith) hab
      (by linarith) hbc hc4 hc7 hcd hd5 hd8
    exact ⟨t, h0, h1, lonelyAt_four g0 g1 g2 g3 g4⟩
  · obtain ⟨t, ht1, ht2, hk⟩ := h6 z ha hm hP
    refine ⟨t, by linarith, by linarith, ?_⟩
    have hg : ∀ i, Good (1 / 6) (t * z i) := by
      intro i
      obtain ⟨k, hk1, hk2⟩ := hk i
      exact good_of_icc (k : ℤ) (by push_cast; linarith) (by push_cast; linarith)
    exact lonelyAt_four (good_of_icc 0 (by push_cast; linarith) (by push_cast; linarith)) (hg 0) (hg 1) (hg 2) (hg 3)

theorem upper_of_prop6 (h6 : RiffordProp6) : UpperBound 4 (1 / 6) (95 / 66) :=
  upper_of_sorted (fun z hm hz => sorted_d4 h6 z hm hz)

/-- `T_4(1/6) = 95/66`, conditional on Rifford's Proposition 6. -/
theorem worstTime_four_of_prop6 (h6 : RiffordProp6) : worstTime 4 (1 / 6) = 95 / 66 :=
  worstTime_eq (upper_of_prop6 h6) T4Lower.lower

end Delta5.WorstTime.T4Cond

#print axioms Delta5.WorstTime.T4Cond.worstTime_four_of_prop6
