/-
  WorstTime/T2: T_2(1/4) = 3/4.
-/
import LRSpectrumFull.Delta5.WorstTime.Basic
import LRSpectrumFull.Delta5.WorstTime.D2Main

open LonelyTime

namespace Delta5.WorstTime.T2

/-! ### Hand lemmas (level 1/4) -/

/-- 2a: `b ≥ 6a` gives a lonely time `≤ 2/3`. -/
theorem lemma_2a {a b : ℝ} (ha : 1 ≤ a) (hb : 6 * a ≤ b) :
    ∃ t, 0 ≤ t ∧ t ≤ 2 / 3 ∧ Good (1 / 4) t ∧ Good (1 / 4) (t * a) ∧ Good (1 / 4) (t * b) := by
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  obtain ⟨t0, h1, h2, hg⟩ := L1 ha
  set r : ℝ := 1 / 12 / a with hr
  have hr0 : 0 < r := by positivity
  have hra : r * a = 1 / 12 := by rw [hr]; field_simp
  have hr1 : r ≤ 1 / 12 := by
    rw [hr, div_le_div_iff₀ ha0 (by norm_num)]; linarith
  obtain ⟨t, ht1, ht2, htg⟩ := exists_good_mul (δ := 1 / 4) (by norm_num) (by norm_num) hb0 (t0 - r) r (by
    rw [div_le_iff₀ hb0]
    have : r * b ≥ r * (6 * a) := mul_le_mul_of_nonneg_left hb hr0.le
    nlinarith)
  refine ⟨t, by linarith, by linarith, good_of_icc 0 (by push_cast; linarith) (by push_cast; linarith), ?_, htg⟩
  refine good_margin (δ' := 1 / 3) (u0 := t0 * a) hg ?_
  rw [← sub_mul, abs_mul, abs_of_pos ha0]
  have h3 : |t - t0| ≤ r := by rw [abs_le]; constructor <;> linarith
  calc |t - t0| * a ≤ r * a := mul_le_mul_of_nonneg_right h3 ha0.le
    _ = 1 / 3 - 1 / 4 := by rw [hra]; norm_num

/-- 2b: `a ≥ 3` gives a lonely time `≤ 3/4`. -/
theorem lemma_2b {a b : ℝ} (ha : 3 ≤ a) (hab : a ≤ b) :
    ∃ t, 0 ≤ t ∧ t ≤ 3 / 4 ∧ Good (1 / 4) t ∧ Good (1 / 4) (t * a) ∧ Good (1 / 4) (t * b) := by
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  set k : ℕ := ⌈(a - 1) / 4⌉₊ with hk
  have hk1 : (a - 1) / 4 ≤ k := Nat.le_ceil _
  have hk2 : (k : ℝ) < (a - 1) / 4 + 1 := Nat.ceil_lt_add_one (by linarith)
  obtain ⟨t, ht1, ht2, htg⟩ := exists_good_mul (δ := 1 / 4) (by norm_num) (by norm_num) hb0
    ((k + 1 / 4) / a) ((1 / 2) / a) (by
      calc 2 * (1 / 4 : ℝ) / b = (1 / 2) / b := by norm_num
        _ ≤ (1 / 2) / a := div_le_div_of_nonneg_left (by norm_num) ha0 hab)
  have hta1 : (k : ℝ) + 1 / 4 ≤ t * a := by
    have := (div_le_iff₀ ha0).1 ht1; linarith
  have hta2 : t * a ≤ (k : ℝ) + 3 / 4 := by
    have h : t * a ≤ ((k + 1 / 4) / a + (1 / 2) / a) * a := mul_le_mul_of_nonneg_right ht2 ha0.le
    have : ((k + 1 / 4) / a + (1 / 2) / a) * a = k + 3 / 4 := by field_simp; ring
    linarith
  have ht0 : 1 / 4 ≤ t := by
    have : 1 / 4 ≤ ((k : ℝ) + 1 / 4) / a := by
      rw [div_le_div_iff₀ (by norm_num) ha0]; linarith
    linarith
  have ht3 : t ≤ 3 / 4 := by
    have : ((k : ℝ) + 1 / 4) / a + (1 / 2) / a ≤ 3 / 4 := by
      rw [← add_div, div_le_iff₀ ha0]; linarith
    linarith
  exact ⟨t, by linarith, ht3, good_of_icc 0 (by push_cast; linarith) (by push_cast; linarith),
    good_of_icc (k : ℤ) (by push_cast; linarith) (by push_cast; linarith), htg⟩

/-! ### Upper bound -/

theorem sorted_d2 (z : Fin 2 → ℝ) (hm : Monotone z) (hz : ∀ i, 1 ≤ z i) :
    ∃ t, 0 ≤ t ∧ t ≤ 3 / 4 ∧ LonelyAt (1 / 4) z t := by
  have hab : z 0 ≤ z 1 := hm (by decide)
  have ha := hz 0
  by_cases h6 : 6 * z 0 ≤ z 1
  · obtain ⟨t, h0, h1, hb, ha', hb'⟩ := lemma_2a ha h6
    exact ⟨t, h0, by linarith, hb, Fin.forall_fin_two.2 ⟨ha', hb'⟩⟩
  by_cases h3 : 3 ≤ z 0
  · obtain ⟨t, h0, h1, hb, ha', hb'⟩ := lemma_2b h3 hab
    exact ⟨t, h0, h1, hb, Fin.forall_fin_two.2 ⟨ha', hb'⟩⟩
  push Not at h6 h3
  have hreg : ∀ c ∈ D2Main.pr.reg, c.i < D2Main.pr.n ∧ c.j < D2Main.pr.n ∧ 0 < c.q ∧
      Zone.extZ D2Main.pr.d z c.i * c.q ≤ c.p * Zone.extZ D2Main.pr.d z c.j := by
    intro c hc
    have e1 : Zone.extZ 2 z 1 = z 0 := by simp [Zone.extZ]
    have e2 : Zone.extZ 2 z 2 = z 1 := by simp [Zone.extZ]
    have e0 : Zone.extZ 2 z 0 = 1 := by simp [Zone.extZ]
    simp only [D2Main.pr, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl <;>
      simp only [D2Main.pr, Zone.Params.n, e0, e1, e2] <;> refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩ <;>
      push_cast <;> linarith
  obtain ⟨t, h0, h1, hl⟩ := Zone.check_sound D2Main.pr D2Main.pr_ok 1000 D2Main.cert D2Main.cert_ok z hz hreg
  have e1 : (((D2Main.pr.P : ℕ) : ℝ) / (D2Main.pr.D : ℕ)) = 1 / 4 := by norm_num [D2Main.pr]
  have e2 : (((D2Main.pr.hn : ℕ) : ℝ) / (D2Main.pr.hd : ℕ)) = 3 / 4 := by norm_num [D2Main.pr]
  rw [e1] at hl
  rw [e2] at h1
  exact ⟨t, h0, h1, hl⟩

theorem upper : UpperBound 2 (1 / 4) (3 / 4) := upper_of_sorted sorted_d2

/-! ### Lower bound: the family `z(ε) = (3/(1-ε), (9/5)/(1-2ε))` -/

theorem lower : LowerBound 2 (1 / 4) (3 / 4) := by
  intro T hT
  set ε : ℝ := min (1 / 2000) ((3 / 4 - T) / 3) with hε
  have hε0 : 0 < ε := lt_min (by norm_num) (by linarith)
  have hε1 : ε ≤ 1 / 2000 := min_le_left _ _
  have hε2 : ε ≤ (3 / 4 - T) / 3 := min_le_right _ _
  set a : ℝ := 3 / (1 - ε) with ha
  set b : ℝ := (9 / 5) / (1 - 2 * ε) with hb
  have h1ε : 0 < 1 - ε := by linarith
  have h12ε : 0 < 1 - 2 * ε := by linarith
  have haε : a * (1 - ε) = 3 := by rw [ha]; field_simp
  have hbε : b * (1 - 2 * ε) = 9 / 5 := by rw [hb]; field_simp
  have ha3 : 3 < a := by nlinarith
  have hb3 : 9 / 5 < b := by nlinarith
  refine ⟨![a, b], ?_, ?_⟩
  · intro i; fin_cases i <;> simp <;> linarith
  · intro t ht0 htT ⟨hg0, hg⟩
    have hga := hg 0
    have hgb := hg 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hga hgb
    have htT' : t < 3 / 4 * (1 - ε) := by linarith
    by_cases c1 : t < 1 / 4
    · exact not_good_of_abs 0 (by rw [Int.cast_zero, sub_zero, abs_of_nonneg ht0]; linarith) hg0
    by_cases c2 : t < 5 / 12 * (1 - ε)
    · refine not_good_of_abs 1 ?_ hga
      push Not at c1
      rw [Int.cast_one, abs_lt]
      have h1 : t * a ≥ 1 / 4 * a := mul_le_mul_of_nonneg_right c1 (by linarith)
      have h2 : t * a < 5 / 12 * (1 - ε) * a := mul_lt_mul_of_pos_right c2 (by linarith)
      constructor <;> nlinarith
    by_cases c3 : t < 25 / 36 * (1 - 2 * ε)
    · refine not_good_of_abs 1 ?_ hgb
      push Not at c2
      rw [Int.cast_one, abs_lt]
      have h1 : t * b ≥ 5 / 12 * (1 - ε) * b := mul_le_mul_of_nonneg_right c2 (by linarith)
      have h2 : t * b < 25 / 36 * (1 - 2 * ε) * b := mul_lt_mul_of_pos_right c3 (by linarith)
      constructor <;> nlinarith
    · refine not_good_of_abs 2 ?_ hga
      push Not at c3
      rw [Int.cast_ofNat, abs_lt]
      have h1 : t * a ≥ 25 / 36 * (1 - 2 * ε) * a := mul_le_mul_of_nonneg_right c3 (by linarith)
      have h2 : t * a < 3 / 4 * (1 - ε) * a := mul_lt_mul_of_pos_right htT' (by linarith)
      have h3 : (25 / 36 * (1 - 2 * ε) * a - 7 / 4) * (1 - ε) = (4 - 29 * ε) / 12 := by
        linear_combination (25 / 36 * (1 - 2 * ε)) * haε
      have h4 : 0 < 25 / 36 * (1 - 2 * ε) * a - 7 / 4 := by
        by_contra hneg
        push Not at hneg
        nlinarith
      constructor <;> nlinarith

theorem worstTime_two : worstTime 2 (1 / 4) = 3 / 4 := worstTime_eq upper lower

end Delta5.WorstTime.T2

#print axioms Delta5.WorstTime.T2.worstTime_two
