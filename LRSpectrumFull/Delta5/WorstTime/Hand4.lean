/-
  WorstTime/Hand4: hand lemmas for the d = 4 (level 1/6) proof of WOW_3: the (c,d) lemma, the three-family
  lemma, and 4B, 4C, 4D, Q4.  All times are `≤ 5/6`.
-/
import LRSpectrumFull.Delta5.WorstTime.T2
import LRSpectrumFull.Delta5.WorstTime.T3

open LonelyTime

namespace Delta5.WorstTime

/-- Margin helper: a level-`δ'` good value stays level-`δ` good when `t` moves by at most `r`. -/
theorem margin_mul {δ δ' t t0 x r B : ℝ} (hg : Good δ' (t0 * x)) (ht : |t - t0| ≤ r) (hx0 : 0 ≤ x)
    (hxB : x ≤ B) (hr : r * B ≤ δ' - δ) : Good δ (t * x) := by
  refine good_margin (δ' := δ') (u0 := t0 * x) hg ?_
  rw [← sub_mul, abs_mul, abs_of_nonneg hx0]
  have hr0 : 0 ≤ r := le_trans (abs_nonneg _) ht
  calc |t - t0| * x ≤ r * B := mul_le_mul ht hxB hx0 hr0
    _ ≤ δ' - δ := hr

/-- Two faster families `c ≤ d`: every closed interval of length `min (2δ(1/c+2/d)) (4δ/c)` has a time good for both. -/
theorem cd_min {δ c d : ℝ} (h0 : 0 < δ) (h6 : 6 * δ ≤ 1) (hc : 0 < c) (hcd : c ≤ d) (q : ℝ) :
    ∃ t, q ≤ t ∧ t ≤ q + min (2 * δ * (1 / c + 2 / d)) (4 * δ / c) ∧ Good δ (t * c) ∧ Good δ (t * d) := by
  have hd : 0 < d := lt_of_lt_of_le hc hcd
  rcases le_total (2 * δ * (1 / c + 2 / d)) (4 * δ / c) with h | h
  · rw [min_eq_left h]
    exact two_family h0 (by linarith) hc hcd q _ (Or.inl le_rfl)
  · rw [min_eq_right h]
    by_cases hcap : 2 * δ / c ≤ (1 - 2 * δ) / d
    · apply two_family h0 (by linarith) hc hcd q _ (Or.inr ⟨hcap, ?_⟩)
      have h1 : 1 / d ≤ 1 / c := one_div_le_one_div_of_le hc hcd
      have e : 4 * δ / c = 2 * δ * (1 / c + 1 / c) := by ring
      rw [e]; exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    · apply two_family h0 (by linarith) hc hcd q _ (Or.inl ?_)
      push Not at hcap
      rw [div_lt_div_iff₀ hd hc] at hcap
      have h2c : 2 * c ≤ d := by nlinarith
      have h1 : 2 / d ≤ 1 / c := by
        rw [div_le_div_iff₀ hd hc]; linarith
      have e : 4 * δ / c = 2 * δ * (1 / c + 1 / c) := by ring
      rw [e]; exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)

/-- Three families: `b` slow, `c ≤ d` faster; if every interval of length `Λ` has a `(c,d)`-good time,
`Λ ≤ (1-2δ)/b` and `ℓ ≥ 2δ/b + 2Λ`, then `[α, α+ℓ]` has a time good for all three. -/
theorem three_family {δ b c d α ℓ Λ : ℝ} (h0 : 0 < δ) (h2 : 2 * δ ≤ 1) (hb : 0 < b) (hΛ0 : 0 ≤ Λ)
    (hΛb : Λ ≤ (1 - 2 * δ) / b)
    (hCD : ∀ q : ℝ, ∃ t, q ≤ t ∧ t ≤ q + Λ ∧ Good δ (t * c) ∧ Good δ (t * d))
    (hℓ : 2 * δ / b + 2 * Λ ≤ ℓ) :
    ∃ t, α ≤ t ∧ t ≤ α + ℓ ∧ Good δ (t * b) ∧ Good δ (t * c) ∧ Good δ (t * d) := by
  obtain ⟨p, n, hp1, hp2, hpq1, hpq2, hpc⟩ := exists_next_good h0 h2 hb α
  have hΛb' : Λ * b ≤ 1 - 2 * δ := by rwa [le_div_iff₀ hb] at hΛb
  have hδb : 0 < 2 * δ / b := by positivity
  by_cases hcase : p + Λ ≤ (n + 1 - δ) / b
  · obtain ⟨t, ht1, ht2, htc, htd⟩ := hCD p
    refine ⟨t, by linarith, by linarith, ?_, htc, htd⟩
    refine good_of_icc n ?_ ?_
    · have : p * b ≤ t * b := mul_le_mul_of_nonneg_right ht1 hb.le
      linarith
    · have h1 : t * b ≤ (p + Λ) * b := mul_le_mul_of_nonneg_right ht2 hb.le
      have h2' : (p + Λ) * b ≤ (n + 1 - δ) := by rwa [le_div_iff₀ hb] at hcase
      linarith
  · push Not at hcase
    have hpα : p = α := by
      rcases hpc with h | h
      · exact h
      · exfalso
        have : p + Λ ≤ (n + 1 - δ) / b := by
          rw [le_div_iff₀ hb]; nlinarith
        linarith
    have he : p ≤ (n + 1 - δ) / b := by rw [le_div_iff₀ hb]; exact hpq2
    have hq2 : ((n : ℝ) + 1 + δ) / b = ((n : ℝ) + 1 - δ) / b + 2 * δ / b := by field_simp; ring
    obtain ⟨t, ht1, ht2, htc, htd⟩ := hCD (((n : ℝ) + 1 + δ) / b)
    refine ⟨t, by linarith, by linarith, ?_, htc, htd⟩
    have hqb : ((n : ℝ) + 1 + δ) / b * b = n + 1 + δ := by field_simp
    refine good_of_icc (n + 1) ?_ ?_
    · have : ((n : ℝ) + 1 + δ) / b * b ≤ t * b := mul_le_mul_of_nonneg_right ht1 hb.le
      push_cast; linarith
    · have h1 : t * b ≤ (((n : ℝ) + 1 + δ) / b + Λ) * b := mul_le_mul_of_nonneg_right ht2 hb.le
      have : (((n : ℝ) + 1 + δ) / b + Λ) * b = n + 1 + δ + Λ * b := by field_simp
      push_cast; linarith

/-- 4B: `b ≥ 5a` gives a time `≤ 5/6` (level 1/6). -/
theorem lemma_4B {a b c d : ℝ} (ha : 1 ≤ a) (hb : 5 * a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) :
    ∃ t, 0 ≤ t ∧ t ≤ 5 / 6 ∧ Good (1 / 6) t ∧ Good (1 / 6) (t * a) ∧ Good (1 / 6) (t * b) ∧
      Good (1 / 6) (t * c) ∧ Good (1 / 6) (t * d) := by
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have hc0 : 0 < c := by linarith
  obtain ⟨t0, h1, h2, hg⟩ := L1 ha
  set r : ℝ := (1 / 6) / a with hr
  have hr0 : 0 < r := by positivity
  have hra : r * a = 1 / 6 := by rw [hr]; field_simp
  have hr1 : r ≤ 1 / 6 := by rw [hr, div_le_iff₀ ha0]; nlinarith
  obtain ⟨n, hn1, hn2⟩ := exists_quai_in (δ := 1 / 6) hb0 (t0 - r)
  obtain ⟨t, ht1, ht2, htc, htd⟩ := cd_min (δ := 1 / 6) (by norm_num) (by norm_num) hc0 hcd (((n : ℝ) + 1 / 6) / b)
  have hΛ : min (2 * (1 / 6 : ℝ) * (1 / c + 2 / d)) (4 * (1 / 6 : ℝ) / c) ≤ (2 / 3) / b := by
    refine (min_le_right _ _).trans ?_
    calc 4 * (1 / 6 : ℝ) / c = (2 / 3) / c := by norm_num
      _ ≤ (2 / 3) / b := div_le_div_of_nonneg_left (by norm_num) hb0 hbc
  have hq1 : (n : ℝ) + 1 / 6 ≤ t * b := by
    have := (div_le_iff₀ hb0).1 ht1; linarith
  have hq2 : t * b ≤ (n : ℝ) + 5 / 6 := by
    have h : t * b ≤ (((n : ℝ) + 1 / 6) / b + (2 / 3) / b) * b :=
      mul_le_mul_of_nonneg_right (ht2.trans (by linarith)) hb0.le
    have : (((n : ℝ) + 1 / 6) / b + (2 / 3) / b) * b = n + 5 / 6 := by field_simp; ring
    linarith
  have hbr : (5 / 3) / b ≤ 2 * r := by
    rw [hr, div_le_iff₀ hb0]
    have : (1 / 6) / a * b ≥ (1 / 6) / a * (5 * a) := mul_le_mul_of_nonneg_left hb (by positivity)
    have e : (1 / 6) / a * (5 * a) = 5 / 6 := by field_simp
    nlinarith
  have hlow : t0 - r ≤ t := by
    have : t0 - r ≤ ((n : ℝ) + 1 / 6) / b := hn1
    linarith
  have hup : t ≤ t0 + r := by
    have h5 : ((n : ℝ) + 1 - 1 / 6) / b ≤ t0 - r + (2 - 2 * (1 / 6)) / b := hn2
    have h6 : ((n : ℝ) + 1 / 6) / b + (2 / 3) / b = ((n : ℝ) + 1 - 1 / 6) / b := by ring
    have h7 : (2 - 2 * (1 / 6 : ℝ)) / b = (5 / 3) / b := by norm_num
    rw [h7] at h5
    linarith
  have hab : |t - t0| ≤ r := by rw [abs_le]; constructor <;> linarith
  refine ⟨t, by linarith, by linarith, good_of_icc 0 (by push_cast; linarith) (by push_cast; linarith), ?_,
    good_of_icc n (by linarith) (by linarith), htc, htd⟩
  exact margin_mul hg hab ha0.le le_rfl (by rw [hra]; norm_num)

/-- 4C: `c ≥ 10 b` gives a time `≤ 5/6` (level 1/6), from the level-1/4 time of `(a,b)`. -/
theorem lemma_4C {a b c d : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) (hc : 10 * b ≤ c) (hcd : c ≤ d) :
    ∃ t, 0 ≤ t ∧ t ≤ 5 / 6 ∧ Good (1 / 6) t ∧ Good (1 / 6) (t * a) ∧ Good (1 / 6) (t * b) ∧
      Good (1 / 6) (t * c) ∧ Good (1 / 6) (t * d) := by
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have hc0 : 0 < c := by linarith
  have hd0 : 0 < d := by linarith
  have hm : Monotone (![a, b] : Fin 2 → ℝ) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all <;> linarith
  obtain ⟨t0, h0, h1, hl⟩ := T2.sorted_d2 ![a, b] hm (by intro i; fin_cases i <;> simp <;> linarith)
  have g0 : Good (1 / 4) t0 := hl.1
  have ga : Good (1 / 4) (t0 * a) := by simpa using hl.2 0
  have gb : Good (1 / 4) (t0 * b) := by simpa using hl.2 1
  have hge : 1 / 4 ≤ t0 := good_ge (by norm_num) g0 h0
  set r : ℝ := (1 / 12) / b with hr
  have hr0 : 0 < r := by positivity
  have hrb : r * b = 1 / 12 := by rw [hr]; field_simp
  obtain ⟨n, hn1, hn2⟩ := exists_quai_in (δ := 1 / 6) hc0 (t0 - r)
  obtain ⟨t, ht1, ht2, htd⟩ := exists_good_mul (δ := 1 / 6) (by norm_num) (by norm_num) hd0
    (((n : ℝ) + 1 / 6) / c) ((2 / 3) / c) (by
      calc 2 * (1 / 6 : ℝ) / d = (1 / 3) / d := by norm_num
        _ ≤ (1 / 3) / c := div_le_div_of_nonneg_left (by norm_num) hc0 hcd
        _ ≤ (2 / 3) / c := div_le_div_of_nonneg_right (by norm_num) hc0.le)
  have htc1 : (n : ℝ) + 1 / 6 ≤ t * c := by
    have := (div_le_iff₀ hc0).1 ht1; linarith
  have htc2 : t * c ≤ (n : ℝ) + 5 / 6 := by
    have h : t * c ≤ (((n : ℝ) + 1 / 6) / c + (2 / 3) / c) * c := mul_le_mul_of_nonneg_right ht2 hc0.le
    have : (((n : ℝ) + 1 / 6) / c + (2 / 3) / c) * c = n + 5 / 6 := by field_simp; ring
    linarith
  have hcr : (5 / 3) / c ≤ 2 * r := by
    rw [hr, div_le_iff₀ hc0]
    have : (1 / 12) / b * c ≥ (1 / 12) / b * (10 * b) := mul_le_mul_of_nonneg_left hc (by positivity)
    have e : (1 / 12) / b * (10 * b) = 5 / 6 := by field_simp; norm_num
    nlinarith
  have hlow : t0 - r ≤ t := by
    have : t0 - r ≤ ((n : ℝ) + 1 / 6) / c := hn1
    linarith
  have hup : t ≤ t0 + r := by
    have h5 : ((n : ℝ) + 1 - 1 / 6) / c ≤ t0 - r + (2 - 2 * (1 / 6)) / c := hn2
    have h6 : ((n : ℝ) + 1 / 6) / c + (2 / 3) / c = ((n : ℝ) + 1 - 1 / 6) / c := by ring
    have h7 : (2 - 2 * (1 / 6 : ℝ)) / c = (5 / 3) / c := by norm_num
    rw [h7] at h5
    linarith
  have hr1 : r ≤ 1 / 12 := by rw [hr, div_le_iff₀ hb0]; nlinarith
  have habs : |t - t0| ≤ r := by rw [abs_le]; constructor <;> linarith
  refine ⟨t, by linarith, by linarith, good_of_icc 0 (by push_cast; linarith) (by push_cast; linarith),
    margin_mul ga habs ha0.le hab (by rw [hrb]; norm_num), margin_mul gb habs hb0.le le_rfl (by rw [hrb]; norm_num),
    good_of_icc n (by linarith) (by linarith), htd⟩

/-- 4D: `d ≥ 5c` gives a time `≤ 5/6` (level 1/6), from the level-1/5 time of `(a,b,c)`. -/
theorem lemma_4D {a b c d : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hd : 5 * c ≤ d) :
    ∃ t, 0 ≤ t ∧ t ≤ 5 / 6 ∧ Good (1 / 6) t ∧ Good (1 / 6) (t * a) ∧ Good (1 / 6) (t * b) ∧
      Good (1 / 6) (t * c) ∧ Good (1 / 6) (t * d) := by
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have hc0 : 0 < c := by linarith
  have hd0 : 0 < d := by linarith
  obtain ⟨t0, h0, h1, g0, ga, gb, gc⟩ := T3.core3 a b c ha hab hbc
  have hge : 1 / 5 ≤ t0 := good_ge (by norm_num) g0 h0
  set r : ℝ := (1 / 30) / c with hr
  have hr0 : 0 < r := by positivity
  have hrc : r * c = 1 / 30 := by rw [hr]; field_simp
  have hr1 : r ≤ 1 / 30 := by rw [hr, div_le_iff₀ hc0]; nlinarith
  obtain ⟨t, ht1, ht2, htd⟩ := exists_good_mul (δ := 1 / 6) (by norm_num) (by norm_num) hd0 (t0 - r) (2 * r) (by
    calc 2 * (1 / 6 : ℝ) / d = (1 / 3) / d := by norm_num
      _ ≤ (1 / 15) / c := by rw [div_le_div_iff₀ hd0 hc0]; linarith
      _ = 2 * r := by rw [hr]; ring)
  have habs : |t - t0| ≤ r := by rw [abs_le]; constructor <;> linarith
  refine ⟨t, by linarith, by linarith, good_of_icc 0 (by push_cast; linarith) (by push_cast; linarith),
    margin_mul ga habs ha0.le (hab.trans hbc) (by rw [hrc]; norm_num),
    margin_mul gb habs hb0.le hbc (by rw [hrc]; norm_num),
    margin_mul gc habs hc0.le le_rfl (by rw [hrc]; norm_num), htd⟩

/-- Q4: `a ≥ 11/5` and (`b ≥ (5/2)a` or `c ≥ 4a` or `a/b + 2a/c + 4a/d ≤ 2`) gives a time `≤ 5/6`. -/
theorem lemma_Q4 {a b c d : ℝ} (ha : 11 / 5 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
    (h : 5 / 2 * a ≤ b ∨ 4 * a ≤ c ∨ a / b + 2 * a / c + 4 * a / d ≤ 2) :
    ∃ t, 0 ≤ t ∧ t ≤ 5 / 6 ∧ Good (1 / 6) t ∧ Good (1 / 6) (t * a) ∧ Good (1 / 6) (t * b) ∧
      Good (1 / 6) (t * c) ∧ Good (1 / 6) (t * d) := by
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have hc0 : 0 < c := by linarith
  have hd0 : 0 < d := by linarith
  set k : ℕ := ⌈(a - 1) / 6⌉₊ with hk
  have hk1 : (a - 1) / 6 ≤ k := Nat.le_ceil _
  have hk2 : (k : ℝ) < (a - 1) / 6 + 1 := Nat.ceil_lt_add_one (by linarith)
  set Λ : ℝ := min (2 * (1 / 6 : ℝ) * (1 / c + 2 / d)) (4 * (1 / 6 : ℝ) / c) with hΛ
  have hΛ0 : 0 ≤ Λ := le_min (by positivity) (by positivity)
  have hΛ1 : Λ ≤ 2 * (1 / 6 : ℝ) * (1 / c + 2 / d) := min_le_left _ _
  have hΛ2 : Λ ≤ (2 / 3) / c := (min_le_right _ _).trans (by norm_num)
  have hΛb : Λ ≤ (1 - 2 * (1 / 6 : ℝ)) / b := by
    refine hΛ2.trans ?_
    calc (2 / 3 : ℝ) / c ≤ (2 / 3) / b := div_le_div_of_nonneg_left (by norm_num) hb0 hbc
      _ = (1 - 2 * (1 / 6 : ℝ)) / b := by norm_num
  have hba : (1 / 3 : ℝ) / b ≤ (1 / 3) / a := div_le_div_of_nonneg_left (by norm_num) ha0 hab
  have hℓ : 2 * (1 / 6 : ℝ) / b + 2 * Λ ≤ (2 / 3) / a := by
    rcases h with h | h | h
    · -- b ≥ (5/2) a
      have h1 : (1 / 3 : ℝ) / b ≤ (2 / 15) / a := by
        rw [div_le_div_iff₀ hb0 ha0]; nlinarith
      have h2 : (2 / 3 : ℝ) / c ≤ (4 / 15) / a := by
        rw [div_le_div_iff₀ hc0 ha0]; nlinarith
      have e : 2 * (1 / 6 : ℝ) / b = (1 / 3) / b := by norm_num
      rw [e]
      have : (2 / 3 : ℝ) / a = (2 / 15) / a + 2 * ((4 / 15) / a) := by ring
      linarith
    · -- c ≥ 4a
      have h1 : (2 / 3 : ℝ) / c ≤ (1 / 6) / a := by
        rw [div_le_div_iff₀ hc0 ha0]; nlinarith
      have e : 2 * (1 / 6 : ℝ) / b = (1 / 3) / b := by norm_num
      rw [e]
      have : (2 / 3 : ℝ) / a = (1 / 3) / a + 2 * ((1 / 6) / a) := by ring
      linarith
    · -- harmonic
      have e1 : 1 / b + 2 / c + 4 / d = (a / b + 2 * a / c + 4 * a / d) / a := by field_simp
      have e2 : 2 * (1 / 6 : ℝ) / b + 2 * (2 * (1 / 6 : ℝ) * (1 / c + 2 / d)) = (1 / 3) * (1 / b + 2 / c + 4 / d) := by
        field_simp; ring
      have e3 : (1 / b + 2 / c + 4 / d) ≤ 2 / a := by
        rw [e1, div_le_div_iff₀ ha0 ha0]; nlinarith
      have : 2 * (1 / 6 : ℝ) / b + 2 * Λ ≤ 2 * (1 / 6 : ℝ) / b + 2 * (2 * (1 / 6 : ℝ) * (1 / c + 2 / d)) := by
        linarith
      have e4 : (2 / 3 : ℝ) / a = (1 / 3) * (2 / a) := by ring
      rw [e4]; linarith
  have hCD : ∀ q : ℝ, ∃ t, q ≤ t ∧ t ≤ q + Λ ∧ Good (1 / 6) (t * c) ∧ Good (1 / 6) (t * d) := fun q =>
    cd_min (δ := 1 / 6) (by norm_num) (by norm_num) hc0 hcd q
  obtain ⟨t, ht1, ht2, htb, htc, htd⟩ := three_family (δ := 1 / 6) (b := b) (c := c) (d := d)
    (α := ((k : ℝ) + 1 / 6) / a) (ℓ := (2 / 3) / a) (Λ := Λ) (by norm_num) (by norm_num) hb0 hΛ0 hΛb hCD hℓ
  have hta1 : (k : ℝ) + 1 / 6 ≤ t * a := by
    have := (div_le_iff₀ ha0).1 ht1; linarith
  have hta2 : t * a ≤ (k : ℝ) + 5 / 6 := by
    have h' : t * a ≤ (((k : ℝ) + 1 / 6) / a + (2 / 3) / a) * a := mul_le_mul_of_nonneg_right ht2 ha0.le
    have : (((k : ℝ) + 1 / 6) / a + (2 / 3) / a) * a = k + 5 / 6 := by field_simp; ring
    linarith
  have ht0 : 1 / 6 ≤ t := by
    have : 1 / 6 ≤ ((k : ℝ) + 1 / 6) / a := by
      rw [le_div_iff₀ ha0]; nlinarith
    linarith
  have ht3 : t ≤ 5 / 6 := by
    have hq : t ≤ ((k : ℝ) + 5 / 6) / a := by
      rw [le_div_iff₀ ha0]; exact hta2
    refine hq.trans ?_
    rw [div_le_iff₀ ha0]
    rcases le_or_gt (5 / 2 : ℝ) a with h52 | h52
    · linarith
    · have hk0 : (0 : ℝ) < k := lt_of_lt_of_le (by linarith) hk1
      have hk0' : 0 < k := by exact_mod_cast hk0
      have hk3 : (k : ℝ) < 2 := by linarith
      have hk3' : k < 2 := by exact_mod_cast hk3
      have hk1' : k = 1 := by omega
      rw [hk1']; push_cast; linarith
  exact ⟨t, by linarith, by linarith, good_of_icc 0 (by push_cast; linarith) (by push_cast; linarith),
    good_of_icc (k : ℤ) (by push_cast; linarith) (by push_cast; linarith), htb, htc, htd⟩

end Delta5.WorstTime
