/-
  New/D/Struct21: PERFECT_A Lemma 2.1 (structure) for `1/5 < δ ≤ 1/4` and every `H'` in `[H_*, H]`.
  If `(a,b)` with `1 ≤ a ≤ b` has no lonely time in `[δ,H']`, then (i)-(v) hold (cleared denominators).
-/
import LRSpectrumFull.Delta5.New.T2.Upper

open LonelyTime

namespace Delta5.New.D.S21

open Delta5.WorstTime Delta5.WorstTime.Mid

set_option maxHeartbeats 4000000 in
theorem struct21 {δ a b H : ℝ} (h5 : 1 / 5 < δ) (h4 : δ ≤ 1 / 4) (ha : 1 ≤ a) (hab : a ≤ b)
    (hH1 : δ * (3 - δ) ≤ H * (1 + δ)) (hH2 : δ * (2 - δ) ≤ H * (1 - δ))
    (hH3 : δ * (1 + δ) ^ 2 ≤ H * (1 - δ) ^ 2)
    (hH4 : δ * ((1 + δ) * (2 + δ) + 2 * δ * (1 - δ)) ≤ H * (2 - δ) * (1 - δ))
    (hHH : H * (1 - δ) ≤ δ * (2 + δ))
    (hno : ∀ t, δ ≤ t → t ≤ H → ¬ (Good δ t ∧ Good δ (t * a) ∧ Good δ (t * b))) :
    1 - δ < δ * b ∧ (1 - δ) * b < (1 + δ) * a ∧ (2 - δ) * a < (1 + δ) * b ∧
      H * b < 2 + δ ∧ a * H < 2 - δ := by
  have hd1 : 0 < 1 - δ := by linarith
  have hδ0 : 0 < δ := by linarith
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have hHpos : 0 < H := by nlinarith
  have hδH : δ ≤ H := by nlinarith
  have hHle : H ≤ 1 - δ := by
    by_contra hc; push Not at hc
    have := mul_lt_mul_of_pos_right hc hd1
    nlinarith
  have hH3' : δ * (1 + δ) < H * (1 - δ) := by
    by_contra hc; push Not at hc
    have h1 := mul_le_mul_of_nonneg_right hc hd1.le
    nlinarith
  have hbase : ∀ t, δ ≤ t → t ≤ H → Good δ t := fun t h1 h2 =>
    good_of_icc 0 (by push_cast; linarith) (by push_cast; linarith)
  -- Fact 2.0: a closed a-quai inside [δ, H] contains a lonely time
  have fact20 : ∀ n : ℤ, δ * a ≤ n + δ → (n : ℝ) + 1 - δ ≤ H * a → False := by
    intro n hn1 hn2
    have hl : 2 * δ / b ≤ (1 - 2 * δ) / a := by
      rw [div_le_div_iff₀ hb0 ha0]; nlinarith
    obtain ⟨t, ht1, ht2, htg⟩ := exists_good_mul hδ0 (by linarith : 2 * δ ≤ 1) hb0
      (((n : ℝ) + δ) / a) ((1 - 2 * δ) / a) hl
    have e1 : (n + δ) ≤ t * a := (div_le_iff₀ ha0).1 ht1 |> fun h => by
      have := (div_le_iff₀ ha0).1 ht1; linarith
    have e2 : t * a ≤ n + 1 - δ := by
      have h : t * a ≤ (((n : ℝ) + δ) / a + (1 - 2 * δ) / a) * a := mul_le_mul_of_nonneg_right ht2 ha0.le
      have : (((n : ℝ) + δ) / a + (1 - 2 * δ) / a) * a = n + 1 - δ := by field_simp; ring
      linarith
    have e3 : δ ≤ t := by
      have : δ ≤ ((n : ℝ) + δ) / a := by rw [le_div_iff₀ ha0]; linarith
      linarith
    have e4 : t ≤ H := by
      have : ((n : ℝ) + δ) / a + (1 - 2 * δ) / a ≤ H := by
        rw [← add_div, div_le_iff₀ ha0]; linarith
      linarith
    exact hno t e3 e4 ⟨hbase t e3 e4, good_of_icc n (by push_cast; linarith) (by push_cast; linarith), htg⟩
  -- (i): δ b > 1 - δ
  have hi : 1 - δ < δ * b := by
    by_contra hc; push Not at hc
    have hδa : δ * a ≤ δ * b := mul_le_mul_of_nonneg_left hab hδ0.le
    exact hno δ le_rfl hδH ⟨hbase δ le_rfl hδH,
      good_of_icc 0 (by push_cast; nlinarith) (by push_cast; linarith),
      good_of_icc 0 (by push_cast; nlinarith) (by push_cast; linarith)⟩
  -- (v): a H < 2 - δ
  have hv : a * H < 2 - δ := by
    by_contra hc; push Not at hc
    by_cases hA : δ * a ≤ 1 + δ
    · exact fact20 1 (by push_cast; linarith) (by push_cast; nlinarith)
    · push Not at hA
      set n0 : ℤ := ⌈δ * (a - 1)⌉ with hn0
      have e1 : δ * (a - 1) ≤ n0 := Int.le_ceil _
      have e2 : (n0 : ℝ) < δ * (a - 1) + 1 := Int.ceil_lt_add_one _
      refine fact20 n0 (by nlinarith) ?_
      have k1 : (H - δ) * (1 + δ) ≥ δ * (2 - 2 * δ) := by nlinarith
      have k2 : a * (H - δ) * (1 + δ) ≥ a * δ * (2 - 2 * δ) := by nlinarith
      have k3 : a * δ * (2 - 2 * δ) > (1 + δ) * (2 - 2 * δ) := by nlinarith
      have k4 : a * (H - δ) > 2 - 2 * δ := by
        have : a * (H - δ) * (1 + δ) > (2 - 2 * δ) * (1 + δ) := by nlinarith
        exact lt_of_mul_lt_mul_right this (by linarith)
      nlinarith
  have haδ : δ * a < 1 - δ := by
    have k1 : a * δ * (2 - δ) < (1 - δ) * (2 - δ) := by
      have h1 : a * (δ * (2 - δ)) ≤ a * (H * (1 - δ)) := mul_le_mul_of_nonneg_left hH2 ha0.le
      have h2 := mul_lt_mul_of_pos_right hv hd1
      nlinarith
    have := lt_of_mul_lt_mul_right k1 (by linarith : (0:ℝ) ≤ 2 - δ)
    linarith
  have hnarrow : (H - δ) * b < 2 * δ → False := by
    intro h2
    have h1 : (H - δ) * (1 - δ) < (H - δ) * (δ * b) := mul_lt_mul_of_pos_left hi (by
      by_contra hc; push Not at hc
      have : H = δ := le_antisymm (by linarith) hδH
      subst this
      nlinarith)
    have h3 := mul_lt_mul_of_pos_left h2 hδ0
    nlinarith
  by_cases hX : H * a ≤ 1 - δ
  · exfalso
    have hbad : ∀ t, δ ≤ t → t ≤ H → ¬ Good δ (t * b) := fun t h1 h2 hb' =>
      hno t h1 h2 ⟨hbase t h1 h2,
        good_of_icc 0 (by push_cast; nlinarith) (by push_cast; nlinarith), hb'⟩
    obtain ⟨n, hn1, hn2⟩ := arc_block hb0 (by linarith) hδH hbad
    exact hnarrow (by nlinarith)
  · push Not at hX
    set q : ℝ := (1 - δ) / a with hq
    have hqa : q * a = 1 - δ := by rw [hq]; field_simp
    have hqH : q ≤ H := by
      have : q * a ≤ H * a := by linarith
      exact le_of_mul_le_mul_right this ha0
    have hδq : δ ≤ q := by
      rw [hq, le_div_iff₀ ha0]; linarith
    have hbad : ∀ t, δ ≤ t → t ≤ q → ¬ Good δ (t * b) := fun t h1 h2 hb' =>
      hno t h1 (h2.trans hqH) ⟨hbase t h1 (h2.trans hqH),
        good_of_icc 0 (by push_cast; nlinarith) (by push_cast; nlinarith), hb'⟩
    obtain ⟨n, hn1, hn2⟩ := arc_block hb0 (by linarith) hδq hbad
    have hqpos : 0 < q := by linarith
    have hn_ge : (1 : ℝ) ≤ n := by
      have hqb : δ * b ≤ q * b := mul_le_mul_of_nonneg_right hδq hb0.le
      have : (0 : ℝ) < n := by linarith
      have : (0 : ℤ) < n := by exact_mod_cast this
      have : (1 : ℤ) ≤ n := by omega
      exact_mod_cast this
    have hq1 : q * (1 - δ) < δ * (1 + δ) := by
      have k1 : q * (n - δ) < δ * (n + δ) := by
        have : q * (n - δ) < q * (δ * b) := mul_lt_mul_of_pos_left hn1 hqpos
        nlinarith
      by_contra hc; push Not at hc
      have k2 := mul_le_mul_of_nonneg_right hc (by linarith : 0 ≤ (n : ℝ) - δ)
      have k3 := mul_lt_mul_of_pos_left k1 hd1
      nlinarith
    set t0 : ℝ := (1 + δ) / a with ht0
    have ht0a : t0 * a = 1 + δ := by rw [ht0]; field_simp
    have hqt0 : q < t0 := by
      have : q * a < t0 * a := by linarith
      exact lt_of_mul_lt_mul_right this ha0.le
    have ht0' : t0 * (1 - δ) = (1 + δ) * q := by
      calc t0 * (1 - δ) = t0 * (q * a) := by rw [hqa]
        _ = q * (t0 * a) := by ring
        _ = (1 + δ) * q := by rw [ht0a]; ring
    have ht0H : t0 < H := by
      have k1 : t0 * (1 - δ) * (1 - δ) < (1 + δ) * (δ * (1 + δ)) := by
        rw [ht0']
        have := mul_lt_mul_of_pos_left hq1 (by linarith : 0 < 1 + δ)
        linarith
      have k2 : (1 + δ) * (δ * (1 + δ)) ≤ H * (1 - δ) * (1 - δ) := by nlinarith
      have : t0 * ((1 - δ) * (1 - δ)) < H * ((1 - δ) * (1 - δ)) := by linarith
      exact lt_of_mul_lt_mul_right this (by positivity)
    have hbad2 : ∀ t, t0 ≤ t → t ≤ H → ¬ Good δ (t * b) := fun t h1 h2 hb' => by
      have hδt : δ ≤ t := by linarith
      have e1 : 1 + δ ≤ t * a := by
        have := mul_le_mul_of_nonneg_right h1 ha0.le
        linarith
      have e2 : t * a ≤ H * a := mul_le_mul_of_nonneg_right h2 ha0.le
      exact hno t hδt h2 ⟨hbase t hδt h2,
        good_of_icc 1 (by push_cast; linarith) (by push_cast; linarith), hb'⟩
    obtain ⟨m, hm1, hm2⟩ := arc_block hb0 (by linarith) ht0H.le hbad2
    have hA1 : H * (n - δ) < δ * (m + δ) := by
      calc H * (n - δ) < H * (δ * b) := mul_lt_mul_of_pos_left hn1 hHpos
        _ = δ * (H * b) := by ring
        _ < δ * (m + δ) := mul_lt_mul_of_pos_left hm2 hδ0
    have e1 : (m - δ) * a < (1 + δ) * b := by
      have := mul_lt_mul_of_pos_right hm1 ha0
      calc ((m : ℝ) - δ) * a < t0 * b * a := this
        _ = (t0 * a) * b := by ring
        _ = (1 + δ) * b := by rw [ht0a]
    have e2 : (1 - δ) * b < (n + δ) * a := by
      have := mul_lt_mul_of_pos_right hn2 ha0
      calc (1 - δ) * b = q * b * a := by rw [← hqa]; ring
        _ < (n + δ) * a := this
    have hA2 : ((m : ℝ) - δ) * (1 - δ) < (1 + δ) * (n + δ) := by
      have k1 := mul_lt_mul_of_pos_right e1 hd1
      have k2 := mul_lt_mul_of_pos_left e2 (by linarith : 0 < 1 + δ)
      have : ((m : ℝ) - δ) * (1 - δ) * a < (1 + δ) * (n + δ) * a := by linarith only [k1, k2]
      exact lt_of_mul_lt_mul_right this ha0.le
    -- n < 2
    have hn2' : (n : ℝ) < 2 := by
      by_contra hc; push Not at hc
      have c1 : H * (1 - δ) * (n - δ) < δ * ((1 + δ) * (n + δ) + 2 * δ * (1 - δ)) := by
        calc H * (1 - δ) * (n - δ) = (H * (n - δ)) * (1 - δ) := by ring
          _ < (δ * (m + δ)) * (1 - δ) := mul_lt_mul_of_pos_right hA1 hd1
          _ = δ * (((m : ℝ) - δ) * (1 - δ) + 2 * δ * (1 - δ)) := by ring
          _ < δ * ((1 + δ) * (n + δ) + 2 * δ * (1 - δ)) :=
              mul_lt_mul_of_pos_left (by linarith only [hA2]) hδ0
      have c2 : (H * (1 - δ) * (2 - δ)) * ((n : ℝ) - δ) ≥
          δ * ((1 + δ) * (2 + δ) + 2 * δ * (1 - δ)) * ((n : ℝ) - δ) :=
        mul_le_mul_of_nonneg_right (by nlinarith) (by linarith)
      have c3 : δ * ((1 + δ) * (2 + δ) + 2 * δ * (1 - δ)) * ((n : ℝ) - δ) ≥
          δ * (2 - δ) * ((1 + δ) * (n + δ) + 2 * δ * (1 - δ)) := by
        have : (n : ℝ) - 2 ≥ 0 := by linarith
        nlinarith [mul_nonneg (mul_nonneg hδ0.le this) hδ0.le, mul_nonneg hδ0.le this]
      have c4 := mul_lt_mul_of_pos_right c1 (by linarith : (0 : ℝ) < 2 - δ)
      nlinarith
    have hn1' : n = 1 := by
      have : n < 2 := by exact_mod_cast hn2'
      have : (1 : ℤ) ≤ n := by exact_mod_cast hn_ge
      omega
    have hn1r : (n : ℝ) = 1 := by exact_mod_cast hn1'
    rw [hn1r] at hA2 e2
    have hm3 : (m : ℝ) < 3 := by
      by_contra hc; push Not at hc
      nlinarith [mul_nonneg (sub_nonneg.2 hc) hd1.le]
    have hmpos : (0 : ℝ) < m := by nlinarith
    have hm2' : m = 2 := by
      have : m < 3 := by exact_mod_cast hm3
      have : (0 : ℤ) < m := by exact_mod_cast hmpos
      by_contra hne
      have hm1' : m = 1 := by omega
      have hm1r : (m : ℝ) = 1 := by exact_mod_cast hm1'
      rw [hm1r] at hm2
      exact hnarrow (by nlinarith)
    have hm2r : (m : ℝ) = 2 := by exact_mod_cast hm2'
    rw [hm2r] at hm2 e1
    refine ⟨hi, by linarith, by linarith, by linarith, hv⟩

#print axioms struct21

end Delta5.New.D.S21
