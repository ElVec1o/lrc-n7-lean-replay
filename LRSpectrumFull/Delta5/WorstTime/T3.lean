/-
  WorstTime/T3: T_3(1/5) = 31/45.
-/
import LRSpectrumFull.Delta5.WorstTime.Hand3
import LRSpectrumFull.Delta5.WorstTime.D2R417
import LRSpectrumFull.Delta5.WorstTime.D3RA
import LRSpectrumFull.Delta5.WorstTime.D3RB
import LRSpectrumFull.Delta5.WorstTime.Ph3

open LonelyTime

namespace Delta5.WorstTime.T3

theorem lonelyAt_three {δ : ℝ} {z : Fin 3 → ℝ} {t : ℝ} (h0 : Good δ t) (h1 : Good δ (t * z 0))
    (h2 : Good δ (t * z 1)) (h3 : Good δ (t * z 2)) : LonelyAt δ z t :=
  ⟨h0, fun i => by fin_cases i; exacts [h1, h2, h3]⟩

/-! ### Proposition 2' : level 4/17, two runners, bound 152/221 -/

theorem prop2p_sorted (a b : ℝ) (ha : 1 ≤ a) (hab : a ≤ b) :
    ∃ t, 0 ≤ t ∧ t ≤ 152 / 221 ∧ Good (4 / 17) t ∧ Good (4 / 17) (t * a) ∧ Good (4 / 17) (t * b) := by
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  by_cases h6 : 24 / 5 * a ≤ b
  · obtain ⟨t, h0, h1, hb, ha', hb'⟩ := lemma_2a_gen (δ := 4 / 17) (by norm_num) (by norm_num) ha
      (by rw [div_le_div_iff₀ hb0 ha0]; nlinarith) hb0
    exact ⟨t, h0, by linarith, hb, ha', hb'⟩
  by_cases h3 : 17 / 5 ≤ a
  · obtain ⟨t, h0, h1, hb, ha', hb'⟩ := lemma_2b_gen (δ := 4 / 17) (c := 152 / 221) (by norm_num)
      (by norm_num) ha hab (by
        have : (2 - 2 * (4 / 17 : ℝ)) / a ≤ 100 / 221 := by
          rw [div_le_iff₀ ha0]; nlinarith
        linarith) (by norm_num)
    exact ⟨t, h0, h1, hb, ha', hb'⟩
  push Not at h6 h3
  let z : Fin 2 → ℝ := ![a, b]
  have hz : ∀ i, 1 ≤ z i := by intro i; fin_cases i <;> simp [z] <;> linarith
  have hreg : ∀ c ∈ D2R417.pr.reg, c.i < D2R417.pr.n ∧ c.j < D2R417.pr.n ∧ 0 < c.q ∧
      Zone.extZ D2R417.pr.d z c.i * c.q ≤ c.p * Zone.extZ D2R417.pr.d z c.j := by
    intro c hc
    have e1 : Zone.extZ 2 z 1 = a := by simp [Zone.extZ, z]
    have e2 : Zone.extZ 2 z 2 = b := by simp [Zone.extZ, z]
    have e0 : Zone.extZ 2 z 0 = 1 := by simp [Zone.extZ]
    simp only [D2R417.pr, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl <;>
      simp only [D2R417.pr, Zone.Params.n, e0, e1, e2] <;> refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩ <;>
      push_cast <;> linarith
  obtain ⟨t, h0, h1, hl⟩ := Zone.check_sound D2R417.pr D2R417.pr_ok 1000 D2R417.cert D2R417.cert_ok z hz hreg
  have e1 : (((D2R417.pr.P : ℕ) : ℝ) / (D2R417.pr.D : ℕ)) = 4 / 17 := by norm_num [D2R417.pr]
  have e2 : (((D2R417.pr.hn : ℕ) : ℝ) / (D2R417.pr.hd : ℕ)) = 152 / 221 := by norm_num [D2R417.pr]
  rw [e1] at hl
  rw [e2] at h1
  have hl' : LonelyAt (4 / 17) z t := hl
  exact ⟨t, h0, h1, hl'.1, hl'.2 0, hl'.2 1⟩

/-! ### Zone applications -/

theorem zoneRA (a b c : ℝ) (h1 : 1 ≤ a) (h2 : a ≤ 81 / 31) (h3 : a ≤ b) (h4 : b ≤ 12 * a) (h5 : b ≤ c)
    (h6 : c ≤ 34 / 3 * b) :
    ∃ t, 0 ≤ t ∧ t ≤ 31 / 45 ∧ Good (1 / 5) t ∧ Good (1 / 5) (t * a) ∧ Good (1 / 5) (t * b) ∧
      Good (1 / 5) (t * c) := by
  let z : Fin 3 → ℝ := ![a, b, c]
  have hz : ∀ i, 1 ≤ z i := by intro i; fin_cases i <;> simp [z] <;> linarith
  have hreg : ∀ k ∈ D3RA.pr.reg, k.i < D3RA.pr.n ∧ k.j < D3RA.pr.n ∧ 0 < k.q ∧
      Zone.extZ D3RA.pr.d z k.i * k.q ≤ k.p * Zone.extZ D3RA.pr.d z k.j := by
    intro k hk
    have e1 : Zone.extZ 3 z 1 = a := by simp [Zone.extZ, z]
    have e2 : Zone.extZ 3 z 2 = b := by simp [Zone.extZ, z]
    have e3 : Zone.extZ 3 z 3 = c := by simp [Zone.extZ, z]
    have e0 : Zone.extZ 3 z 0 = 1 := by simp [Zone.extZ]
    simp only [D3RA.pr, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [D3RA.pr, Zone.Params.n, e0, e1, e2, e3] <;>
      refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩ <;> push_cast <;> linarith
  obtain ⟨t, h0, h1', hl⟩ := Zone.check_sound D3RA.pr D3RA.pr_ok 1000 D3RA.cert D3RA.cert_ok z hz hreg
  have e1 : (((D3RA.pr.P : ℕ) : ℝ) / (D3RA.pr.D : ℕ)) = 1 / 5 := by norm_num [D3RA.pr]
  have e2 : (((D3RA.pr.hn : ℕ) : ℝ) / (D3RA.pr.hd : ℕ)) = 31 / 45 := by norm_num [D3RA.pr]
  rw [e1] at hl
  rw [e2] at h1'
  have hl' : LonelyAt (1 / 5) z t := hl
  exact ⟨t, h0, h1', hl'.1, hl'.2 0, hl'.2 1, hl'.2 2⟩

theorem zoneRB (a b c : ℝ) (h1 : 81 / 31 ≤ a) (h2 : a ≤ 36) (h3 : a ≤ b) (h4 : b ≤ 14 / 9 * a) (h5 : b ≤ c)
    (h6 : c ≤ 4 * a) :
    ∃ t, 0 ≤ t ∧ t ≤ 31 / 45 ∧ Good (1 / 5) t ∧ Good (1 / 5) (t * a) ∧ Good (1 / 5) (t * b) ∧
      Good (1 / 5) (t * c) := by
  let z : Fin 3 → ℝ := ![a, b, c]
  have hz : ∀ i, 1 ≤ z i := by intro i; fin_cases i <;> simp [z] <;> linarith
  have hreg : ∀ k ∈ D3RB.pr.reg, k.i < D3RB.pr.n ∧ k.j < D3RB.pr.n ∧ 0 < k.q ∧
      Zone.extZ D3RB.pr.d z k.i * k.q ≤ k.p * Zone.extZ D3RB.pr.d z k.j := by
    intro k hk
    have e1 : Zone.extZ 3 z 1 = a := by simp [Zone.extZ, z]
    have e2 : Zone.extZ 3 z 2 = b := by simp [Zone.extZ, z]
    have e3 : Zone.extZ 3 z 3 = c := by simp [Zone.extZ, z]
    have e0 : Zone.extZ 3 z 0 = 1 := by simp [Zone.extZ]
    simp only [D3RB.pr, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [D3RB.pr, Zone.Params.n, e0, e1, e2, e3] <;>
      refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩ <;> push_cast <;> linarith
  obtain ⟨t, h0, h1', hl⟩ := Zone.check_sound D3RB.pr D3RB.pr_ok 1000 D3RB.cert D3RB.cert_ok z hz hreg
  have e1 : (((D3RB.pr.P : ℕ) : ℝ) / (D3RB.pr.D : ℕ)) = 1 / 5 := by norm_num [D3RB.pr]
  have e2 : (((D3RB.pr.hn : ℕ) : ℝ) / (D3RB.pr.hd : ℕ)) = 31 / 45 := by norm_num [D3RB.pr]
  rw [e1] at hl
  rw [e2] at h1'
  have hl' : LonelyAt (1 / 5) z t := hl
  exact ⟨t, h0, h1', hl'.1, hl'.2 0, hl'.2 1, hl'.2 2⟩

/-! ### The phase statement and Lemma P (z_1 ≥ 36) -/

theorem phase_d3 (a b c : ℝ) (h1 : 36 ≤ a) (h3 : a ≤ b) (h4 : b ≤ 14 / 9 * a) (h5 : b ≤ c)
    (h6 : c ≤ 4 * a) :
    ∃ t, 0 ≤ t ∧ t ≤ 31 / 45 ∧ Good (1 / 5) t ∧ Good (1 / 5) (t * a) ∧ Good (1 / 5) (t * b) ∧
      Good (1 / 5) (t * c) := by
  have ha0 : 0 < a := by linarith
  let zs : ℕ → ℝ := fun i => if i = 0 then b else c
  have hphi : ∀ X : ℕ → ℝ, (∀ i < 2, 0 ≤ X i ∧ X i ≤ 1) →
      ∃ j : ℕ, 1 ≤ j ∧ j ≤ 3 ∧ ∃ v : ℝ, 1 / ((5 : ℕ) : ℝ) ≤ v ∧ v ≤ 1 - 1 / ((5 : ℕ) : ℝ) ∧
        ∀ i < 2, Good (1 / ((5 : ℕ) : ℝ)) (j * X i + v * (zs i / a)) := by
    intro X hX
    have hbox : Phase.InBox Ph3.cfg Ph3.lo Ph3.hi (fun i => zs i / a) X := by
      intro k hk
      have hM : ((Ph3.cfg.M : ℕ) : ℝ) = 1099511627776 := by norm_num [Ph3.cfg]
      have r1 : 1 ≤ b / a := by rw [le_div_iff₀ ha0]; linarith
      have r2 : b / a ≤ 25 / 16 := by rw [div_le_iff₀ ha0]; linarith
      have r3 : 1 ≤ c / a := by rw [le_div_iff₀ ha0]; linarith
      have r4 : c / a ≤ 4 := by rw [div_le_iff₀ ha0]; linarith
      have hk4 : k < 4 := by simpa [Ph3.cfg] using hk
      interval_cases k
      · simp [Phase.coord, Ph3.lo, Ph3.hi, Ph3.cfg, zs]
        constructor <;> nlinarith
      · simp [Phase.coord, Ph3.lo, Ph3.hi, Ph3.cfg, zs]
        constructor <;> nlinarith
      · have := hX 0 (by norm_num)
        simp [Phase.coord, Ph3.lo, Ph3.hi, Ph3.cfg]
        constructor <;> nlinarith [this.1, this.2]
      · have := hX 1 (by norm_num)
        simp [Phase.coord, Ph3.lo, Ph3.hi, Ph3.cfg]
        constructor <;> nlinarith [this.1, this.2]
    have hsort : ∀ i, i + 1 < Ph3.cfg.NF → (fun i => zs i / a) i ≤ (fun i => zs i / a) (i + 1) := by
      intro i hi
      have : i = 0 := by simp [Ph3.cfg] at hi; omega
      subst this
      simp only [zs]; norm_num
      exact div_le_div_of_nonneg_right h5 ha0.le
    have := Phase.go_sound Ph3.cfg (by norm_num [Ph3.cfg]) (by norm_num [Ph3.cfg]) 1000 Ph3.lo Ph3.hi
      Ph3.cert [] (by simp [Ph3.lo, Ph3.cfg]) (by simp [Ph3.hi, Ph3.cfg]) (by
        have h := Ph3.cert_ok
        unfold Phase.check at h
        split at h
        · rename_i hs; exact hs
        · simp at h) _ X hsort hbox
    exact this
  obtain ⟨t, ht1, ht2, hg1, hg2⟩ := lemma_P (D := 5) (J := 3) (by norm_num) (z0 := a) (by linarith) 2 zs hphi
  have hb : (3 * (((a : ℝ) + (5 : ℕ) - 1) / (5 : ℕ)) + (1 - 1 / ((5 : ℕ) : ℝ))) / a ≤ 31 / 45 := by
    rw [div_le_iff₀ ha0]; push_cast; nlinarith
  push_cast at ht1 ht2 hg1 hg2
  have hgb : Good (1 / 5) t := good_of_icc 0 (by push_cast; linarith) (by push_cast; linarith)
  exact ⟨t, by linarith, by linarith, hgb, hg1, hg2 0 (by norm_num), hg2 1 (by norm_num)⟩

/-! ### Upper bound -/

theorem core3 (a b c : ℝ) (ha : 1 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) :
    ∃ t, 0 ≤ t ∧ t ≤ 31 / 45 ∧ Good (1 / 5) t ∧ Good (1 / 5) (t * a) ∧ Good (1 / 5) (t * b) ∧
      Good (1 / 5) (t * c) := by
  by_cases hA : a ≤ 81 / 31
  · by_cases h12 : 12 * a ≤ b
    · obtain ⟨t, h0, h1, g⟩ := lemma_3ii ha h12 hbc
      exact ⟨t, h0, by linarith, g⟩
    by_cases h34 : 34 / 3 * b ≤ c
    · obtain ⟨t0, h0, h0', g0, g1, g2⟩ := prop2p_sorted a b ha hab
      obtain ⟨t, h, h1, g⟩ := lemma_3i ha hab h34 g0 g1 g2 h0 h0'
      exact ⟨t, h, by linarith, g⟩
    push Not at h12 h34
    exact zoneRA a b c ha hA hab h12.le hbc h34.le
  · push Not at hA
    by_cases hq : 14 / 9 * a ≤ b ∨ 4 * a ≤ c
    · exact lemma_Q3 hA.le hab hbc hq
    push Not at hq
    by_cases h36 : a ≤ 36
    · exact zoneRB a b c hA.le h36 hab hq.1.le hbc hq.2.le
    · push Not at h36
      exact phase_d3 a b c h36.le hab hq.1.le hbc hq.2.le

theorem sorted_d3 (z : Fin 3 → ℝ) (hm : Monotone z) (hz : ∀ i, 1 ≤ z i) :
    ∃ t, 0 ≤ t ∧ t ≤ 31 / 45 ∧ LonelyAt (1 / 5) z t := by
  have hab : z 0 ≤ z 1 := hm (by decide)
  have hbc : z 1 ≤ z 2 := hm (by decide)
  obtain ⟨t, h0, h1, g0, g1, g2, g3⟩ := core3 (z 0) (z 1) (z 2) (hz 0) hab hbc
  exact ⟨t, h0, h1, lonelyAt_three g0 g1 g2 g3⟩

theorem upper : UpperBound 3 (1 / 5) (31 / 45) := upper_of_sorted sorted_d3

/-! ### Lower bound: `z(ε) = (9/(1-ε), (36/11)/(1-2ε), (24/11)/(1-3ε))` -/

theorem lower : LowerBound 3 (1 / 5) (31 / 45) := by
  intro T hT
  set ε : ℝ := min (1 / 3000) ((31 / 45 - T) / 3) with hε
  have hε0 : 0 < ε := lt_min (by norm_num) (by linarith)
  have hε1 : ε ≤ 1 / 3000 := min_le_left _ _
  have hε2 : ε ≤ (31 / 45 - T) / 3 := min_le_right _ _
  set A : ℝ := 9 / (1 - ε) with hA
  set B : ℝ := (36 / 11) / (1 - 2 * ε) with hB
  set C : ℝ := (24 / 11) / (1 - 3 * ε) with hC
  have h1 : 0 < 1 - ε := by linarith
  have h2 : 0 < 1 - 2 * ε := by linarith
  have h3 : 0 < 1 - 3 * ε := by linarith
  have hAe : A * (1 - ε) = 9 := by rw [hA]; field_simp
  have hBe : B * (1 - 2 * ε) = 36 / 11 := by rw [hB]; field_simp
  have hCe : C * (1 - 3 * ε) = 24 / 11 := by rw [hC]; field_simp
  have hA9 : 9 < A := by nlinarith
  have hB3 : 36 / 11 < B := by nlinarith
  have hC3 : 24 / 11 < C := by nlinarith
  have hA10 : A ≤ 10 := by rw [hA, div_le_iff₀ h1]; linarith
  have hεA : ε * A ≤ 1 / 3000 * 10 := mul_le_mul hε1 hA10 (by linarith) (by norm_num)
  have hεApos : 0 < ε * A := mul_pos hε0 (by linarith)
  have hεBpos : 0 < ε * B := mul_pos hε0 (by linarith)
  have hεCpos : 0 < ε * C := mul_pos hε0 (by linarith)
  refine ⟨![A, B, C], ?_, ?_⟩
  · intro i; fin_cases i <;> simp <;> linarith
  · intro t ht0 htT ⟨hg0, hg⟩
    have hga : Good (1 / 5) (t * A) := by simpa using hg 0
    have hgb : Good (1 / 5) (t * B) := by simpa using hg 1
    have hgc : Good (1 / 5) (t * C) := by simpa using hg 2
    have htT' : t < 31 / 45 * (1 - ε) := by
      have : 31 / 45 * ε ≤ ε := by linarith
      linarith
    by_cases c1 : t < 1 / 5
    · exact not_good_of_abs 0 (by rw [Int.cast_zero, sub_zero, abs_of_nonneg ht0]; linarith) hg0
    by_cases c2 : t < 11 / 45 * (1 - ε)
    · refine not_good_of_abs 2 ?_ hga
      push Not at c1
      rw [Int.cast_ofNat, abs_lt]
      have u1 : t * A ≥ 1 / 5 * A := mul_le_mul_of_nonneg_right c1 (by linarith)
      have u2 : t * A < 11 / 45 * (1 - ε) * A := mul_lt_mul_of_pos_right c2 (by linarith)
      constructor <;> linarith
    by_cases c3 : t < 11 / 30 * (1 - 2 * ε)
    · refine not_good_of_abs 1 ?_ hgb
      push Not at c2
      rw [Int.cast_one, abs_lt]
      have u1 : t * B ≥ 11 / 45 * (1 - ε) * B := mul_le_mul_of_nonneg_right c2 (by linarith)
      have u2 : t * B < 11 / 30 * (1 - 2 * ε) * B := mul_lt_mul_of_pos_right c3 (by linarith)
      constructor <;> linarith
    by_cases c4 : t < 11 / 20 * (1 - 3 * ε)
    · refine not_good_of_abs 1 ?_ hgc
      push Not at c3
      rw [Int.cast_one, abs_lt]
      have u1 : t * C ≥ 11 / 30 * (1 - 2 * ε) * C := mul_le_mul_of_nonneg_right c3 (by linarith)
      have u2 : t * C < 11 / 20 * (1 - 3 * ε) * C := mul_lt_mul_of_pos_right c4 (by linarith)
      constructor <;> linarith
    by_cases c5 : t < 26 / 45 * (1 - ε)
    · refine not_good_of_abs 5 ?_ hga
      push Not at c4
      rw [Int.cast_ofNat, abs_lt]
      have u1 : t * A ≥ 11 / 20 * (1 - 3 * ε) * A := mul_le_mul_of_nonneg_right c4 (by linarith)
      have u2 : t * A < 26 / 45 * (1 - ε) * A := mul_lt_mul_of_pos_right c5 (by linarith)
      constructor <;> linarith
    by_cases c6 : t < 121 / 180 * (1 - 2 * ε)
    · refine not_good_of_abs 2 ?_ hgb
      push Not at c5
      rw [Int.cast_ofNat, abs_lt]
      have u1 : t * B ≥ 26 / 45 * (1 - ε) * B := mul_le_mul_of_nonneg_right c5 (by linarith)
      have u2 : t * B < 121 / 180 * (1 - 2 * ε) * B := mul_lt_mul_of_pos_right c6 (by linarith)
      constructor <;> linarith
    · refine not_good_of_abs 6 ?_ hga
      push Not at c6
      rw [Int.cast_ofNat, abs_lt]
      have u1 : t * A ≥ 121 / 180 * (1 - 2 * ε) * A := mul_le_mul_of_nonneg_right c6 (by linarith)
      have u2 : t * A < 31 / 45 * (1 - ε) * A := mul_lt_mul_of_pos_right htT' (by linarith)
      constructor <;> linarith only [u1, u2, hAe, hεA, hεApos, hε0, hε1]

theorem worstTime_three : worstTime 3 (1 / 5) = 31 / 45 := worstTime_eq upper lower

end Delta5.WorstTime.T3

#print axioms Delta5.WorstTime.T3.worstTime_three
