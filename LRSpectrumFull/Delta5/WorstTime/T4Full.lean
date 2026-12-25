/-
  WorstTime/T4Full: `T_4(1/6) = 95/66`, self-contained (route 1 of WOW_3), no Rifford proposition.

  Upper bound by the case split of WOW_3, section 3 (sorted speeds `a ≤ b ≤ c ≤ d`, `a ≥ 1`):
  * `d ≥ 5c`: 4D.   From here `d < 5c`.
  * `a ≥ 25`: Q4, or the phase statement PHI(6,3,4) with Lemma P.
  * `11/5 ≤ a ≤ 25`: Q4, or the zone certificate `d4_RB`.
  * `a ≤ 11/5`: 4B, 4C, or the zone certificate `d4_RA`.
-/
import LRSpectrumFull.Delta5.WorstTime.Hand4
import LRSpectrumFull.Delta5.WorstTime.D4RAAsm
import LRSpectrumFull.Delta5.WorstTime.D4RBAsm
import LRSpectrumFull.Delta5.WorstTime.Ph4Asm
import LRSpectrumFull.Delta5.WorstTime.T4Lower
import LRSpectrumFull.Delta5.WorstTime.T4Cond

open LonelyTime

namespace Delta5.WorstTime.T4Full

theorem zoneRA4 (a b c d : ℝ) (h1 : 1 ≤ a) (h2 : a ≤ 11 / 5) (h3 : a ≤ b) (h4 : b ≤ 5 * a) (h5 : b ≤ c)
    (h6 : c ≤ 10 * b) (h7 : c ≤ d) (h8 : d ≤ 5 * c) :
    ∃ t, 0 ≤ t ∧ t ≤ 95 / 66 ∧ Good (1 / 6) t ∧ Good (1 / 6) (t * a) ∧ Good (1 / 6) (t * b) ∧
      Good (1 / 6) (t * c) ∧ Good (1 / 6) (t * d) := by
  let z : Fin 4 → ℝ := ![a, b, c, d]
  have hz : ∀ i, 1 ≤ z i := by intro i; fin_cases i <;> simp [z] <;> linarith
  have hreg : ∀ k ∈ D4RA.pr.reg, k.i < D4RA.pr.n ∧ k.j < D4RA.pr.n ∧ 0 < k.q ∧
      Zone.extZ D4RA.pr.d z k.i * k.q ≤ k.p * Zone.extZ D4RA.pr.d z k.j := by
    intro k hk
    have e1 : Zone.extZ 4 z 1 = a := by simp [Zone.extZ, z]
    have e2 : Zone.extZ 4 z 2 = b := by simp [Zone.extZ, z]
    have e3 : Zone.extZ 4 z 3 = c := by simp [Zone.extZ, z]
    have e4 : Zone.extZ 4 z 4 = d := by simp [Zone.extZ, z]
    have e0 : Zone.extZ 4 z 0 = 1 := by simp [Zone.extZ]
    simp only [D4RA.pr, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [D4RA.pr, Zone.Params.n, e0, e1, e2, e3, e4] <;>
      refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩ <;> push_cast <;> linarith
  obtain ⟨t, h0, h1', hl⟩ := Zone.check_sound_Q D4RA.pr D4RA.pr_ok 1000 D4RA.G.top z hz hreg
  have e1 : (((D4RA.pr.P : ℕ) : ℝ) / (D4RA.pr.D : ℕ)) = 1 / 6 := by norm_num [D4RA.pr]
  have e2 : (((D4RA.pr.hn : ℕ) : ℝ) / (D4RA.pr.hd : ℕ)) = 95 / 66 := by norm_num [D4RA.pr]
  rw [e1] at hl
  rw [e2] at h1'
  have hl' : LonelyAt (1 / 6) z t := hl
  exact ⟨t, h0, h1', hl'.1, hl'.2 0, hl'.2 1, hl'.2 2, hl'.2 3⟩

theorem zoneRB4 (a b c d : ℝ) (h1 : 11 / 5 ≤ a) (h2 : a ≤ 25) (h3 : a ≤ b) (h4 : b ≤ 5 / 2 * a) (h5 : b ≤ c)
    (h6 : c ≤ 4 * a) (h7 : c ≤ d) (h8 : d ≤ 5 * c) :
    ∃ t, 0 ≤ t ∧ t ≤ 95 / 66 ∧ Good (1 / 6) t ∧ Good (1 / 6) (t * a) ∧ Good (1 / 6) (t * b) ∧
      Good (1 / 6) (t * c) ∧ Good (1 / 6) (t * d) := by
  let z : Fin 4 → ℝ := ![a, b, c, d]
  have hz : ∀ i, 1 ≤ z i := by intro i; fin_cases i <;> simp [z] <;> linarith
  have hreg : ∀ k ∈ D4RB.pr.reg, k.i < D4RB.pr.n ∧ k.j < D4RB.pr.n ∧ 0 < k.q ∧
      Zone.extZ D4RB.pr.d z k.i * k.q ≤ k.p * Zone.extZ D4RB.pr.d z k.j := by
    intro k hk
    have e1 : Zone.extZ 4 z 1 = a := by simp [Zone.extZ, z]
    have e2 : Zone.extZ 4 z 2 = b := by simp [Zone.extZ, z]
    have e3 : Zone.extZ 4 z 3 = c := by simp [Zone.extZ, z]
    have e4 : Zone.extZ 4 z 4 = d := by simp [Zone.extZ, z]
    have e0 : Zone.extZ 4 z 0 = 1 := by simp [Zone.extZ]
    simp only [D4RB.pr, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [D4RB.pr, Zone.Params.n, e0, e1, e2, e3, e4] <;>
      refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩ <;> push_cast <;> linarith
  obtain ⟨t, h0, h1', hl⟩ := Zone.check_sound_R D4RB.pr D4RB.pr_ok 1000 3 D4RB.G.top z hz hreg
  have e1 : (((D4RB.pr.P : ℕ) : ℝ) / (D4RB.pr.D : ℕ)) = 1 / 6 := by norm_num [D4RB.pr]
  have e2 : (((D4RB.pr.hn : ℕ) : ℝ) / (D4RB.pr.hd : ℕ)) = 95 / 66 := by norm_num [D4RB.pr]
  rw [e1] at hl
  rw [e2] at h1'
  have hl' : LonelyAt (1 / 6) z t := hl
  exact ⟨t, h0, h1', hl'.1, hl'.2 0, hl'.2 1, hl'.2 2, hl'.2 3⟩

/-! ### The phase statement PHI(6,3,4) and Lemma P (`a ≥ 25`) -/

theorem phase_d4 (a b c d : ℝ) (h1 : 25 ≤ a) (h3 : a ≤ b) (h4 : b < 5 / 2 * a) (h5 : b ≤ c)
    (h6 : c < 4 * a) (h7 : c ≤ d) (h8 : d ≤ 5 * c) (hh : 2 < a / b + 2 * a / c + 4 * a / d) :
    ∃ t, 0 ≤ t ∧ t ≤ 5 / 6 ∧ Good (1 / 6) t ∧ Good (1 / 6) (t * a) ∧ Good (1 / 6) (t * b) ∧
      Good (1 / 6) (t * c) ∧ Good (1 / 6) (t * d) := by
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have hc0 : 0 < c := by linarith
  have hd0 : 0 < d := by linarith
  let zs : ℕ → ℝ := fun i => if i = 0 then b else if i = 1 then c else d
  have hphi : ∀ X : ℕ → ℝ, (∀ i < 3, 0 ≤ X i ∧ X i ≤ 1) →
      ∃ j : ℕ, 1 ≤ j ∧ j ≤ 4 ∧ ∃ v : ℝ, 1 / ((6 : ℕ) : ℝ) ≤ v ∧ v ≤ 1 - 1 / ((6 : ℕ) : ℝ) ∧
        ∀ i < 3, Good (1 / ((6 : ℕ) : ℝ)) (j * X i + v * (zs i / a)) := by
    intro X hX
    have r1 : 1 ≤ b / a := by rw [le_div_iff₀ ha0]; linarith
    have r2 : b / a ≤ 5 / 2 := by rw [div_le_iff₀ ha0]; linarith
    have r3 : 1 ≤ c / a := by rw [le_div_iff₀ ha0]; linarith
    have r4 : c / a ≤ 4 := by rw [div_le_iff₀ ha0]; linarith
    have r5 : 1 ≤ d / a := by rw [le_div_iff₀ ha0]; linarith
    have r6 : d / a ≤ 20 := by rw [div_le_iff₀ ha0]; nlinarith
    have hdom : Phase.Dom Ph4.cfg (fun i => zs i / a) := by
      refine ⟨?_, ?_, ?_⟩
      · intro i hi
        have h3' : i + 1 < 3 := hi
        have : i < 2 := by omega
        interval_cases i
        · simp only [zs]; norm_num
          exact div_le_div_of_nonneg_right h5 ha0.le
        · simp only [zs]; norm_num
          exact div_le_div_of_nonneg_right h7 ha0.le
      · simp only [zs, Ph4.cfg]; norm_num
        rw [div_le_iff₀ ha0]
        have : 5 * (c / a) * a = 5 * c := by field_simp
        linarith
      · simp only [zs, Ph4.cfg]; norm_num
        have e2 : 2 / (c / a) = 2 * a / c := by field_simp
        have e3 : 4 / (d / a) = 4 * a / d := by field_simp
        rw [e2, e3]; exact hh
    have hbox : Phase.InBox Ph4.cfg.c Ph4.lo Ph4.hi (fun i => zs i / a) X := by
      intro k hk
      have hM : ((Ph4.cfg.c.M : ℕ) : ℝ) = 1099511627776 := by norm_num [Ph4.cfg]
      have hk6 : k < 6 := by simpa [Ph4.cfg] using hk
      interval_cases k
      · simp [Phase.coord, Ph4.lo, Ph4.hi, Ph4.cfg, zs]
        constructor <;> nlinarith
      · simp [Phase.coord, Ph4.lo, Ph4.hi, Ph4.cfg, zs]
        constructor <;> nlinarith
      · simp [Phase.coord, Ph4.lo, Ph4.hi, Ph4.cfg, zs]
        constructor <;> nlinarith
      · have := hX 0 (by norm_num)
        simp [Phase.coord, Ph4.lo, Ph4.hi, Ph4.cfg]
        constructor <;> nlinarith [this.1, this.2]
      · have := hX 1 (by norm_num)
        simp [Phase.coord, Ph4.lo, Ph4.hi, Ph4.cfg]
        constructor <;> nlinarith [this.1, this.2]
      · have := hX 2 (by norm_num)
        simp [Phase.coord, Ph4.lo, Ph4.hi, Ph4.cfg]
        constructor <;> nlinarith [this.1, this.2]
    exact Phase.topP_sound_R Ph4.cfg (by norm_num [Ph4.cfg]) (by norm_num [Ph4.cfg]) (by norm_num [Ph4.cfg]) 1000 5
      Ph4.lo Ph4.hi (by simp [Ph4.lo, Ph4.cfg]) (by simp [Ph4.hi, Ph4.cfg]) Ph4.G.top _ X hdom hbox
  obtain ⟨t, ht1, ht2, hg1, hg2⟩ := lemma_P (D := 6) (J := 4) (by norm_num) (z0 := a) (by linarith) 3 zs hphi
  have hb : (4 * (((a : ℝ) + (6 : ℕ) - 1) / (6 : ℕ)) + (1 - 1 / ((6 : ℕ) : ℝ))) / a ≤ 5 / 6 := by
    rw [div_le_iff₀ ha0]; push_cast; nlinarith
  push_cast at ht1 ht2 hg1 hg2
  have hgb : Good (1 / 6) t := good_of_icc 0 (by push_cast; linarith) (by push_cast; linarith)
  exact ⟨t, by linarith, by linarith, hgb, hg1, hg2 0 (by norm_num), hg2 1 (by norm_num), hg2 2 (by norm_num)⟩

/-! ### The upper bound -/

theorem core4 (a b c d : ℝ) (ha : 1 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) :
    ∃ t, 0 ≤ t ∧ t ≤ 95 / 66 ∧ Good (1 / 6) t ∧ Good (1 / 6) (t * a) ∧ Good (1 / 6) (t * b) ∧
      Good (1 / 6) (t * c) ∧ Good (1 / 6) (t * d) := by
  have wk : ∀ t : ℝ, t ≤ 5 / 6 → t ≤ 95 / 66 := fun t ht => by linarith
  by_cases h4D : 5 * c ≤ d
  · obtain ⟨t, h0, h1, g⟩ := lemma_4D ha hab hbc h4D
    exact ⟨t, h0, wk t h1, g⟩
  push Not at h4D
  by_cases hA25 : 25 ≤ a
  · by_cases hq : 5 / 2 * a ≤ b ∨ 4 * a ≤ c ∨ a / b + 2 * a / c + 4 * a / d ≤ 2
    · obtain ⟨t, h0, h1, g⟩ := lemma_Q4 (by linarith) hab hbc hcd hq
      exact ⟨t, h0, wk t h1, g⟩
    · push Not at hq
      obtain ⟨t, h0, h1, g⟩ := phase_d4 a b c d hA25 hab hq.1 hbc hq.2.1 hcd h4D.le hq.2.2
      exact ⟨t, h0, wk t h1, g⟩
  push Not at hA25
  by_cases h11 : 11 / 5 ≤ a
  · by_cases hq : 5 / 2 * a ≤ b ∨ 4 * a ≤ c ∨ a / b + 2 * a / c + 4 * a / d ≤ 2
    · obtain ⟨t, h0, h1, g⟩ := lemma_Q4 h11 hab hbc hcd hq
      exact ⟨t, h0, wk t h1, g⟩
    · push Not at hq
      exact zoneRB4 a b c d h11 hA25.le hab hq.1.le hbc hq.2.1.le hcd h4D.le
  push Not at h11
  by_cases hB : 5 * a ≤ b
  · obtain ⟨t, h0, h1, g⟩ := lemma_4B ha hB hbc hcd
    exact ⟨t, h0, wk t h1, g⟩
  by_cases hC : 10 * b ≤ c
  · obtain ⟨t, h0, h1, g⟩ := lemma_4C ha hab hC hcd
    exact ⟨t, h0, wk t h1, g⟩
  push Not at hB hC
  exact zoneRA4 a b c d ha h11.le hab hB.le hbc hC.le hcd h4D.le

theorem sorted_d4 (z : Fin 4 → ℝ) (hm : Monotone z) (hz : ∀ i, 1 ≤ z i) :
    ∃ t, 0 ≤ t ∧ t ≤ 95 / 66 ∧ LonelyAt (1 / 6) z t := by
  have hab : z 0 ≤ z 1 := hm (by decide)
  have hbc : z 1 ≤ z 2 := hm (by decide)
  have hcd : z 2 ≤ z 3 := hm (by decide)
  obtain ⟨t, h0, h1, g0, g1, g2, g3, g4⟩ := core4 (z 0) (z 1) (z 2) (z 3) (hz 0) hab hbc hcd
  exact ⟨t, h0, h1, T4Cond.lonelyAt_four g0 g1 g2 g3 g4⟩

theorem upper : UpperBound 4 (1 / 6) (95 / 66) := upper_of_sorted sorted_d4

/-- `T_4(1/6) = 95/66`. -/
theorem worstTime_four : worstTime 4 (1 / 6) = 95 / 66 := worstTime_eq upper T4Lower.lower

end Delta5.WorstTime.T4Full

#print axioms Delta5.WorstTime.T4Full.worstTime_four
