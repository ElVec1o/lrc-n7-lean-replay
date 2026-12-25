import LRSpectrumFull.Delta5.New.A.Basic

/-!
# New.A.MW: Theorem MW (moving witness), K6_ROUTE_B/PROOFS.md sec. 1 (refereed in K6_MWLEAF/REFEREE.md)

Setting: carrier speed `x > 0`, offsets `e_i ≥ 0`, runners `y_i = x + e_i`, window `t ∈ [s, s + 1/x]`.

* `mw_core`  : the bare argument (any `y_i`, the hypothesis already stated for every `t` of the window).
* `mw`       : paper form: the drift arcs `[s e_i, (s + 1/x) e_i]` avoid the open arc `(a, b)` mod 1, `b - a ≥ 2/9`.
* `mw_box`   : box form: `e_i ∈ [lo_i, hi_i]`, `0 ≤ lo_i`, `x ≥ x0 > 0`, `sh ≥ s + 1/x0`, `s ≥ 0`;
               the arcs `[s lo_i, sh hi_i]` avoid `(a, b)`.
* `mw_gap`   : gap form: the points `s e_i` leave an open gap `(a, a + g)` mod 1 with `g ≥ 2/9 + E/x`, `e_i ≤ E`.
Referee wording points applied: the gap is on the circle (`∀ k : ℤ`), `E` is any upper bound of the `e_i`
(no `E/x < 1` hypothesis is needed in this formulation), and `0 ≤ lo_i` is an explicit hypothesis of the box form.
The paper's `s ≥ 0` is needed only in the box form.
-/

open CoveringAtInfinity

namespace Delta5.New.A

/-- **Theorem MW, core.** -/
theorem mw_core {ι : Type*} (x s c : ℝ) (hx : 0 < x) (y : ι → ℝ)
    (h : ∀ i, ∀ t, s ≤ t → t ≤ s + 1 / x → 1 / 9 ≤ nd (t * (y i - x) - c)) :
    ∃ t, s ≤ t ∧ t ≤ s + 1 / x ∧ ∀ i, 1 / 9 ≤ nd (t * y i) := by
  set k : ℤ := ⌈s * x + c⌉ with hk
  have hk1 := Int.le_ceil (s * x + c)
  have hk2 := Int.ceil_lt_add_one (s * x + c)
  rw [← hk] at hk1 hk2
  have ht1 : s ≤ (k - c) / x := by
    rw [le_div_iff₀ hx]; linarith
  have ht2 : (k - c) / x ≤ s + 1 / x := by
    rw [div_le_iff₀ hx, add_mul, one_div, inv_mul_cancel₀ hx.ne']; linarith
  refine ⟨(k - c) / x, ht1, ht2, fun i => ?_⟩
  have h0 := h i ((k - c) / x) ht1 ht2
  have e : (k - c) / x * y i = ((k - c) / x * (y i - x) - c) + (k : ℝ) := by
    field_simp; ring
  rw [e, nd_add_int]
  exact h0

/-- **Theorem MW** (paper form). -/
theorem mw {ι : Type*} (x s a b : ℝ) (hx : 0 < x) (hab : 2 / 9 ≤ b - a) (e : ι → ℝ)
    (he : ∀ i, 0 ≤ e i)
    (hP : ∀ i u, s * e i ≤ u → u ≤ (s + 1 / x) * e i → Avoids u a b) :
    ∃ t, s ≤ t ∧ t ≤ s + 1 / x ∧ ∀ i, 1 / 9 ≤ nd (t * (x + e i)) := by
  refine mw_core x s ((a + b) / 2) hx (fun i => x + e i) (fun i t ht1 ht2 => ?_)
  have e1 : t * (x + e i - x) = t * e i := by ring
  rw [e1]
  exact le_nd_of_avoids hab (hP i _ (mul_le_mul_of_nonneg_right ht1 (he i))
    (mul_le_mul_of_nonneg_right ht2 (he i)))

/-- **Theorem MW, box form** (the certifier's test: one `(s, sh, box)` covers the box times the ray `x ≥ x0`). -/
theorem mw_box {ι : Type*} (x x0 s sh a b : ℝ) (hx0 : 0 < x0) (hx : x0 ≤ x) (hs : 0 ≤ s)
    (hsh : s + 1 / x0 ≤ sh) (hab : 2 / 9 ≤ b - a) (e lo hi : ι → ℝ)
    (hlo : ∀ i, 0 ≤ lo i) (he : ∀ i, lo i ≤ e i ∧ e i ≤ hi i)
    (hP : ∀ i u, s * lo i ≤ u → u ≤ sh * hi i → Avoids u a b) :
    ∃ t, s ≤ t ∧ t ≤ s + 1 / x ∧ t ≤ sh ∧ ∀ i, 1 / 9 ≤ nd (t * (x + e i)) := by
  have hxpos : 0 < x := lt_of_lt_of_le hx0 hx
  have hinv : 1 / x ≤ 1 / x0 := one_div_le_one_div_of_le hx0 hx
  have hinvpos : 0 < 1 / x := by positivity
  obtain ⟨t, h1, h2, h3⟩ := mw x s a b hxpos hab e (fun i => le_trans (hlo i) (he i).1)
    (fun i u hu1 hu2 => by
      have e0 : 0 ≤ e i := le_trans (hlo i) (he i).1
      apply hP i u
      · exact le_trans (mul_le_mul_of_nonneg_left (he i).1 hs) hu1
      · refine le_trans hu2 (le_trans (mul_le_mul_of_nonneg_right (show s + 1 / x ≤ sh by linarith) e0) ?_)
        exact mul_le_mul_of_nonneg_left (he i).2 (by linarith))
  exact ⟨t, h1, h2, by linarith, h3⟩

/-- **Theorem MW, gap form.** The points `s e_i` (on `R/Z`) leave the open gap `(a, a + g)` free, with
`g ≥ 2/9 + E/x` and every `e_i ∈ [0, E]`. -/
theorem mw_gap {ι : Type*} (x s a g E : ℝ) (hx : 0 < x) (hg : 2 / 9 + E / x ≤ g) (e : ι → ℝ)
    (he : ∀ i, 0 ≤ e i) (hE : ∀ i, e i ≤ E)
    (hgap : ∀ i, ∀ k : ℤ, ¬ (a + k < s * e i ∧ s * e i < a + g + k)) :
    ∃ t, s ≤ t ∧ t ≤ s + 1 / x ∧ ∀ i, 1 / 9 ≤ nd (t * (x + e i)) := by
  refine mw x s (a + E / x) (a + g) hx (by linarith) e he (fun i u hu1 hu2 k hk => ?_)
  apply hgap i k
  have hdiv : e i / x ≤ E / x := div_le_div_of_nonneg_right (hE i) hx.le
  have e1 : (s + 1 / x) * e i = s * e i + e i / x := by ring
  rw [e1] at hu2
  constructor <;> linarith [hk.1, hk.2]

end Delta5.New.A
