/-
  WorstTime/Hand3: hand lemmas for the d = 2 (levels 1/4, 4/17) and d = 3 (level 1/5) proofs.
-/
import LRSpectrumFull.Delta5.WorstTime.Hand

open LonelyTime

namespace Delta5.WorstTime

/-- 2a, general level: `2δ/b ≤ (1/3-δ)/a` gives a lonely time `≤ 2/3`. -/
theorem lemma_2a_gen {δ a b : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 4) (ha : 1 ≤ a)
    (hb : 2 * δ / b ≤ (1 / 3 - δ) / a) (hb0 : 0 < b) :
    ∃ t, 0 ≤ t ∧ t ≤ 2 / 3 ∧ Good δ t ∧ Good δ (t * a) ∧ Good δ (t * b) := by
  have ha0 : 0 < a := by linarith
  obtain ⟨t0, h1, h2, hg⟩ := L1 ha
  set r : ℝ := (1 / 3 - δ) / a with hr
  have hr0 : 0 < r := by rw [hr]; apply div_pos <;> linarith
  have hra : r * a = 1 / 3 - δ := by rw [hr]; field_simp
  have hr1 : r ≤ 1 / 3 - δ := by
    rw [hr, div_le_iff₀ ha0]; nlinarith
  obtain ⟨t, ht1, ht2, htg⟩ := exists_good_mul (δ := δ) hδ0 (by linarith) hb0 (t0 - r) r hb
  refine ⟨t, by linarith, by linarith, good_of_icc 0 (by push_cast; linarith) (by push_cast; linarith), ?_, htg⟩
  refine good_margin (δ' := 1 / 3) (u0 := t0 * a) hg ?_
  rw [← sub_mul, abs_mul, abs_of_pos ha0]
  have h3 : |t - t0| ≤ r := by rw [abs_le]; constructor <;> linarith
  calc |t - t0| * a ≤ r * a := mul_le_mul_of_nonneg_right h3 ha0.le
    _ = 1 / 3 - δ := hra

/-- 2b, general level. -/
theorem lemma_2b_gen {δ c a b : ℝ} (hδ0 : 0 < δ) (hδ : 4 * δ ≤ 1) (ha : 1 ≤ a) (hab : a ≤ b)
    (hc : δ + (2 - 2 * δ) / a ≤ c) (hc1 : c ≤ 1 - δ) :
    ∃ t, 0 ≤ t ∧ t ≤ c ∧ Good δ t ∧ Good δ (t * a) ∧ Good δ (t * b) := by
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  set k : ℕ := ⌈δ * (a - 1)⌉₊ with hk
  have hk1 : δ * (a - 1) ≤ k := Nat.le_ceil _
  have hk2 : (k : ℝ) < δ * (a - 1) + 1 := Nat.ceil_lt_add_one (by nlinarith)
  obtain ⟨t, ht1, ht2, htg⟩ := exists_good_mul (δ := δ) hδ0 (by linarith) hb0
    ((k + δ) / a) ((1 - 2 * δ) / a) (by
      calc 2 * δ / b ≤ 2 * δ / a := div_le_div_of_nonneg_left (by linarith) ha0 hab
        _ ≤ (1 - 2 * δ) / a := div_le_div_of_nonneg_right (by linarith) ha0.le)
  have hta1 : (k : ℝ) + δ ≤ t * a := by
    have := (div_le_iff₀ ha0).1 ht1; linarith
  have hta2 : t * a ≤ (k : ℝ) + 1 - δ := by
    have h : t * a ≤ ((k + δ) / a + (1 - 2 * δ) / a) * a := mul_le_mul_of_nonneg_right ht2 ha0.le
    have : ((k + δ) / a + (1 - 2 * δ) / a) * a = k + 1 - δ := by field_simp; ring
    linarith
  have ht0 : δ ≤ t := by
    have : δ ≤ ((k : ℝ) + δ) / a := by
      rw [le_div_iff₀ ha0]; nlinarith
    linarith
  have ht3 : t ≤ c := by
    have : ((k : ℝ) + δ) / a + (1 - 2 * δ) / a ≤ c := by
      rw [← add_div, div_le_iff₀ ha0]
      have h5 : (δ + (2 - 2 * δ) / a) * a = δ * a + 2 - 2 * δ := by field_simp; ring
      have h6 : (δ + (2 - 2 * δ) / a) * a ≤ c * a := mul_le_mul_of_nonneg_right hc ha0.le
      nlinarith
    linarith
  exact ⟨t, by linarith, ht3, good_of_icc 0 (by push_cast; linarith) (by push_cast; linarith),
    good_of_icc (k : ℤ) (by push_cast; linarith) (by push_cast; linarith), htg⟩

/-- A complete quai of speed `w` inside `[α, α + (2-2δ)/w]`. -/
theorem exists_quai_in {δ w : ℝ} (hw : 0 < w) (α : ℝ) :
    ∃ n : ℤ, α ≤ ((n : ℝ) + δ) / w ∧ ((n : ℝ) + 1 - δ) / w ≤ α + (2 - 2 * δ) / w := by
  set n : ℤ := ⌈α * w - δ⌉ with hn
  have h1 : α * w - δ ≤ n := Int.le_ceil _
  have h2 : (n : ℝ) < α * w - δ + 1 := Int.ceil_lt_add_one _
  refine ⟨n, ?_, ?_⟩
  · rw [le_div_iff₀ hw]; linarith
  · rw [div_le_iff₀ hw]
    have : (α + (2 - 2 * δ) / w) * w = α * w + 2 - 2 * δ := by field_simp; ring
    rw [this]; linarith

/-- 3ii: `b ≥ 12 a` (level 1/5) gives a lonely time `≤ 2/3`. -/
theorem lemma_3ii {a b c : ℝ} (ha : 1 ≤ a) (hb : 12 * a ≤ b) (hbc : b ≤ c) :
    ∃ t, 0 ≤ t ∧ t ≤ 2 / 3 ∧ Good (1 / 5) t ∧ Good (1 / 5) (t * a) ∧ Good (1 / 5) (t * b) ∧
      Good (1 / 5) (t * c) := by
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have hc0 : 0 < c := by linarith
  obtain ⟨t0, h1, h2, hg⟩ := L1 ha
  set r : ℝ := (2 / 15) / a with hr
  have hr0 : 0 < r := by positivity
  have hra : r * a = 2 / 15 := by rw [hr]; field_simp
  obtain ⟨n, hn1, hn2⟩ := exists_quai_in (δ := 1 / 5) hb0 (t0 - r)
  obtain ⟨t, ht1, ht2, htg⟩ := exists_good_mul (δ := 1 / 5) (by norm_num) (by norm_num) hc0
    ((n + 1 / 5) / b) ((3 / 5) / b) (by
      calc 2 * (1 / 5 : ℝ) / c = (2 / 5) / c := by norm_num
        _ ≤ (2 / 5) / b := div_le_div_of_nonneg_left (by norm_num) hb0 hbc
        _ ≤ (3 / 5) / b := div_le_div_of_nonneg_right (by norm_num) hb0.le)
  have htb1 : (n : ℝ) + 1 / 5 ≤ t * b := by
    have := (div_le_iff₀ hb0).1 ht1; linarith
  have htb2 : t * b ≤ (n : ℝ) + 4 / 5 := by
    have h : t * b ≤ ((n + 1 / 5) / b + (3 / 5) / b) * b := mul_le_mul_of_nonneg_right ht2 hb0.le
    have : ((n + 1 / 5) / b + (3 / 5) / b) * b = n + 4 / 5 := by field_simp; ring
    linarith
  have hrb : (8 / 5) / b ≤ r := by
    rw [hr, div_le_div_iff₀ hb0 ha0]; nlinarith
  have hlow : t0 - r ≤ t := by
    have : t0 - r ≤ (n + 1 / 5) / b := hn1
    linarith
  have hup : t ≤ t0 := by
    have h5 : ((n : ℝ) + 1 - 1 / 5) / b ≤ t0 - r + (2 - 2 * (1 / 5)) / b := hn2
    have h6 : ((n : ℝ) + 1 / 5) / b + (3 / 5) / b = ((n : ℝ) + 1 - 1 / 5) / b := by ring
    have h7 : (2 - 2 * (1 / 5 : ℝ)) / b = (8 / 5) / b := by norm_num
    rw [h7] at h5
    linarith
  have hr1 : r ≤ 2 / 15 := by rw [hr, div_le_iff₀ ha0]; nlinarith
  refine ⟨t, by linarith, by linarith, good_of_icc 0 (by push_cast; linarith) (by push_cast; linarith), ?_,
    good_of_icc n (by linarith) (by linarith), htg⟩
  refine good_margin (δ' := 1 / 3) (u0 := t0 * a) hg ?_
  rw [← sub_mul, abs_mul, abs_of_pos ha0]
  have h3 : |t - t0| ≤ r := by rw [abs_le]; constructor <;> linarith
  calc |t - t0| * a ≤ r * a := mul_le_mul_of_nonneg_right h3 ha0.le
    _ = 1 / 3 - 1 / 5 := by rw [hra]; norm_num

/-- 3i: from a level-4/17 time of `a ≤ b`, and `c ≥ (34/3) b`, a level-1/5 time `≤` the same bound. -/
theorem lemma_3i {a b c t0 : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) (hbc : 34 / 3 * b ≤ c)
    (hg0 : Good (4 / 17) t0) (hg1 : Good (4 / 17) (t0 * a)) (hg2 : Good (4 / 17) (t0 * b))
    (ht0 : 0 ≤ t0) (ht0' : t0 ≤ 152 / 221) :
    ∃ t, 0 ≤ t ∧ t ≤ 152 / 221 ∧ Good (1 / 5) t ∧ Good (1 / 5) (t * a) ∧ Good (1 / 5) (t * b) ∧
      Good (1 / 5) (t * c) := by
  have hb0 : 0 < b := by linarith
  have ha0 : 0 < a := by linarith
  have hc0 : 0 < c := by linarith
  have hge := good_ge (by norm_num) hg0 ht0
  set r : ℝ := (3 / 85) / b with hr
  have hr0 : 0 < r := by positivity
  have hrb : r * b = 3 / 85 := by rw [hr]; field_simp
  have hr1 : r ≤ 3 / 85 := by rw [hr, div_le_iff₀ hb0]; nlinarith
  obtain ⟨t, ht1, ht2, htg⟩ := exists_good_mul (δ := 1 / 5) (by norm_num) (by norm_num) hc0 (t0 - r) r (by
    rw [div_le_iff₀ hc0]
    have : r * c ≥ r * (34 / 3 * b) := mul_le_mul_of_nonneg_left hbc hr0.le
    nlinarith)
  have h3 : |t - t0| ≤ r := by rw [abs_le]; constructor <;> linarith
  have hm : ∀ x : ℝ, 0 ≤ x → x ≤ b → Good (4 / 17) (t0 * x) → Good (1 / 5) (t * x) := by
    intro x hx0 hxb hgx
    refine good_margin (δ' := 4 / 17) (u0 := t0 * x) hgx ?_
    rw [← sub_mul, abs_mul, abs_of_nonneg hx0]
    calc |t - t0| * x ≤ r * b := mul_le_mul h3 hxb hx0 hr0.le
      _ = 4 / 17 - 1 / 5 := by rw [hrb]; norm_num
  refine ⟨t, by linarith, by linarith, ?_, hm a ha0.le hab hg1, hm b hb0.le le_rfl hg2, htg⟩
  exact good_of_icc 0 (by push_cast; linarith) (by push_cast; linarith)

/-- Q3: `a ≥ 81/31`, and `b ≥ (14/9) a` or `c ≥ 4a` gives a lonely time `≤ 31/45` (level 1/5). -/
theorem lemma_Q3 {a b c : ℝ} (ha : 81 / 31 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (h : 14 / 9 * a ≤ b ∨ 4 * a ≤ c) :
    ∃ t, 0 ≤ t ∧ t ≤ 31 / 45 ∧ Good (1 / 5) t ∧ Good (1 / 5) (t * a) ∧ Good (1 / 5) (t * b) ∧
      Good (1 / 5) (t * c) := by
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have hc0 : 0 < c := by linarith
  set k : ℕ := ⌈(a - 1) / 5⌉₊ with hk
  have hk1 : (a - 1) / 5 ≤ k := Nat.le_ceil _
  have hk2 : (k : ℝ) < (a - 1) / 5 + 1 := Nat.ceil_lt_add_one (by linarith)
  have hX : 1 / b ≤ 1 / a := one_div_le_one_div_of_le ha0 hab
  have hY : 1 / c ≤ 1 / b := one_div_le_one_div_of_le hb0 hbc
  have hA : 0 < 1 / a := by positivity
  have hYpos : 0 < 1 / c := by positivity
  have hΛ : 2 * (1 / 5 : ℝ) * (1 / b + 2 / c) ≤ (3 / 5) / a ∨
      (2 * (1 / 5 : ℝ) / b ≤ (1 - 2 * (1 / 5 : ℝ)) / c ∧ 2 * (1 / 5 : ℝ) * (1 / b + 1 / c) ≤ (3 / 5) / a) := by
    have e1 : (3 / 5 : ℝ) / a = 3 / 5 * (1 / a) := by ring
    have e2 : (2 : ℝ) / c = 2 * (1 / c) := by ring
    have e3 : 2 * (1 / 5 : ℝ) / b = 2 / 5 * (1 / b) := by ring
    have e4 : (1 - 2 * (1 / 5 : ℝ)) / c = 3 / 5 * (1 / c) := by ring
    rw [e1, e2, e3, e4]
    rcases h with h | h
    · have hXb : 1 / b ≤ 9 / 14 * (1 / a) := by
        have : 1 / b ≤ 1 / (14 / 9 * a) := one_div_le_one_div_of_le (by positivity) h
        calc 1 / b ≤ 1 / (14 / 9 * a) := this
          _ = 9 / 14 * (1 / a) := by field_simp
      by_cases hcap : 2 / 5 * (1 / b) ≤ 3 / 5 * (1 / c)
      · right; refine ⟨hcap, ?_⟩; nlinarith
      · left; push Not at hcap; nlinarith
    · left
      have hYc : 1 / c ≤ 1 / (4 * a) := one_div_le_one_div_of_le (by positivity) h
      have : 1 / (4 * a) = 1 / 4 * (1 / a) := by field_simp
      nlinarith
  obtain ⟨t, ht1, ht2, htb, htc⟩ := two_family (δ := 1 / 5) (by norm_num) (by norm_num) hb0 hbc
    ((k + 1 / 5) / a) ((3 / 5) / a) hΛ
  have hta1 : (k : ℝ) + 1 / 5 ≤ t * a := by
    have := (div_le_iff₀ ha0).1 ht1; linarith
  have hta2 : t * a ≤ (k : ℝ) + 4 / 5 := by
    have h' : t * a ≤ ((k + 1 / 5) / a + (3 / 5) / a) * a := mul_le_mul_of_nonneg_right ht2 ha0.le
    have : ((k + 1 / 5) / a + (3 / 5) / a) * a = k + 4 / 5 := by field_simp; ring
    linarith
  have ht0 : 1 / 5 ≤ t := by
    have : 1 / 5 ≤ ((k : ℝ) + 1 / 5) / a := by
      rw [le_div_iff₀ ha0]; nlinarith
    linarith
  have ht3 : t ≤ 31 / 45 := by
    have hq : t ≤ ((k : ℝ) + 4 / 5) / a := by
      rw [le_div_iff₀ ha0]; exact hta2
    refine hq.trans ?_
    rw [div_le_iff₀ ha0]
    rcases le_or_gt (k : ℝ) 1 with hk1' | hk2'
    · -- k = 1 (k ≥ 1 since a > 1)
      have : (1 : ℝ) ≤ k := by
        have : 0 < (a - 1) / 5 := by linarith
        have hk0 : (0 : ℝ) < k := lt_of_lt_of_le this hk1
        have : 0 < k := by exact_mod_cast hk0
        exact_mod_cast this
      have hk1'' : (k : ℝ) = 1 := le_antisymm hk1' this
      rw [hk1'']; nlinarith
    · -- k ≥ 2
      have h2' : (2 : ℝ) ≤ k := by
        have : 1 < k := by exact_mod_cast hk2'
        exact_mod_cast this
      nlinarith
  exact ⟨t, by linarith, by linarith, good_of_icc 0 (by push_cast; linarith) (by push_cast; linarith),
    good_of_icc (k : ℤ) (by push_cast; linarith) (by push_cast; linarith), htb, htc⟩

end Delta5.WorstTime
