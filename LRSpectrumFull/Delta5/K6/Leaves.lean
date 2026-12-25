import LRSpectrumFull.Delta5.K6.Frame
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Rat.Floor

/-!
# Delta5.K6.Leaves: leaf kinds M, N (K6_MULTI PROOFS secs. 2-3), B, F (m ≤ 3), E, T for `k6Frame`

* Lemma G (`winOK`): a window `[u, w]` lies in one lap of `R` and every point of every (clamped) box is in one
  closed good arc over it.  Same test as `lem_g` of `hk6mchk.rs`.
* **Sweep leaf** (`swCheck`, used by kinds M and N).  At level `a ∈ {4,5,6}` the base runner `v = z a` is
  handled exactly against an explicit list of windows; the `6 - a` speeds above it by the free constants
  `c' = fNeed (6 - a) ∈ {0, 2/9, 4/9}`.  A window `(p, q)` and a lap `n ≥ 0` give the closed interval
  `ivl p q c' n = [max((n + 1/9 + c')/q, c'/(q - p)), (n + 8/9 - c')/p]` of good base speeds (Lemma N;
  for `c' = 0` it is the complement of Lemma M's bad set, the good set being `⋃ₙ [(n+1/9)/q, (n+8/9)/p]`).
  The certificate lists the pairs `(window, lap)` of a covering chain of `[cc0, c1]` (checked by `chainOK`).
  Unbounded base (`a = 6` only, leaf M): a proper window `(p, q)` and `N` with `10p - 8q ≤ 9N(q - p)` cover
  every `v ≥ (9N + 1)/(9q)` (`tail_cov`, the exact form of Lemma M(iii)); the chain covers `[cc0, (9N+1)/(9q)]`.
  The checker `hk6mchk` intersects bad sets (M) or sweeps sorted intervals (N); the Lean test is the same
  statement with the sweep order supplied by the certificate.  Open (strict) intervals of the checker's N
  leaf at `m - 1 = 2` are replaced by the closed ones: `two_bound` is strict, so length `≥ 4/(9v)` suffices.
* `freeF1/2/3`: one, two, three runners of speed `≥ v` miss some point of every closed interval of length
  `≥ 2/(9v)`, `≥ 4/(9v)`, `≥ 44/(63v)` (from `one_runner`, `two_bound`, `three_free` of `New.A`).
-/

open CoveringAtInfinity Delta5.Plan.All Delta5.New.A

namespace Delta5.K6

lemma qle {a b : ℚ} (h : a ≤ b) : (a : ℝ) ≤ (b : ℝ) := Rat.cast_le.2 h

lemma nd_of_good {y : ℝ} {k : ℤ} (h1 : (k : ℝ) + 1 / 9 ≤ y) (h2 : y ≤ (k : ℝ) + 8 / 9) : 1 / 9 ≤ nd y := by
  by_contra hc
  push_neg at hc
  obtain ⟨m, hm⟩ := nd_lt_iff.1 hc
  exact not_goodZD_of_near (by norm_num) (by norm_num) hm ⟨k, h1, by linarith⟩

/-! ## Lemma G -/

def boxOK (u w : ℚ) (c : ℚ × ℚ) : Bool :=
  decide (0 ≤ ⌊u * c.1 - 1 / 9⌋) && decide (w * c.2 ≤ (⌊u * c.1 - 1 / 9⌋ : ℚ) + 8 / 9)

def winOK (bs : List (ℚ × ℚ)) (u w : ℚ) : Bool :=
  decide (1 / 9 ≤ u) && decide (u ≤ w) && (decide (w ≤ 8 / 9) || decide (10 / 9 ≤ u ∧ w ≤ 17 / 9)) &&
    (clamp bs).all (boxOK u w)

theorem boxesOK_sound {z : ℕ → ℝ} (hpos : ∀ i, 0 ≤ z i) (u w : ℚ) (hu : 0 ≤ u) (huw : u ≤ w) :
    ∀ (cs : List (ℚ × ℚ)) (i : ℕ), InB z i cs → cs.all (boxOK u w) = true →
      ∀ t : ℝ, (u : ℝ) ≤ t → t ≤ w → ∀ j, i ≤ j → j < i + cs.length → 1 / 9 ≤ nd (t * z j)
  | [], i, _, _, t, _, _, j, h1, h2 => by simp at h2; omega
  | c :: cs, i, hB, hall, t, ht1, ht2, j, h1, h2 => by
    simp only [List.all_cons, Bool.and_eq_true] at hall
    rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
    · have hc := hall.1
      simp only [boxOK, Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨hk0, hk⟩ := hc
      have hkq : ((⌊u * c.1 - 1 / 9⌋ : ℤ) : ℚ) ≤ u * c.1 - 1 / 9 := Int.floor_le _
      have hkR : ((⌊u * c.1 - 1 / 9⌋ : ℤ) : ℝ) ≤ (u : ℝ) * c.1 - 1 / 9 := by have h' := qle hkq; push_cast at h'; linarith
      have hwR : (w : ℝ) * c.2 ≤ ((⌊u * c.1 - 1 / 9⌋ : ℤ) : ℝ) + 8 / 9 := by have h' := qle hk; push_cast at h'; linarith
      have huR : (0 : ℝ) ≤ u := by exact_mod_cast hu
      have hwR0 : (0 : ℝ) ≤ w := by have : (u : ℝ) ≤ w := by exact_mod_cast huw
                                    linarith
      have h0 : 0 ≤ z i := hpos i
      obtain ⟨⟨hl, hh⟩, -⟩ := hB
      apply nd_of_good (k := ⌊u * c.1 - 1 / 9⌋)
      · have a1 : (u : ℝ) * c.1 ≤ u * z i := mul_le_mul_of_nonneg_left hl huR
        have a2 : (u : ℝ) * z i ≤ t * z i := mul_le_mul_of_nonneg_right ht1 h0
        linarith
      · have a1 : t * z i ≤ w * z i := mul_le_mul_of_nonneg_right ht2 h0
        have a2 : (w : ℝ) * z i ≤ w * c.2 := mul_le_mul_of_nonneg_left hh hwR0
        linarith
    · exact boxesOK_sound hpos u w hu huw cs (i + 1) hB.2 hall.2 t ht1 ht2 j hlt
        (by simp only [List.length_cons] at h2; omega)

lemma winOK_basic {bs : List (ℚ × ℚ)} {u w : ℚ} (h : winOK bs u w = true) : 1 / 9 ≤ u ∧ u ≤ w := by
  simp only [winOK, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1, h.1.1.2⟩

theorem winOK_sound {bs : List (ℚ × ℚ)} {u w : ℚ} (h : winOK bs u w = true) {z : ℕ → ℝ} (hz : Monotone z)
    (hpos : ∀ i, 0 ≤ z i) (hB : InB z 0 bs) (t : ℝ) (ht1 : (u : ℝ) ≤ t) (ht2 : t ≤ w) :
    InR t ∧ ∀ j, j < bs.length → 1 / 9 ≤ nd (t * z j) := by
  simp only [winOK, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hu, huw⟩, hR⟩, hall⟩ := h
  have huR : (1 / 9 : ℝ) ≤ u := by have h' := qle hu; push_cast at h'; linarith
  refine ⟨?_, fun j hj => ?_⟩
  · rcases hR with hR | ⟨hR1, hR2⟩
    · have : (w : ℝ) ≤ 8 / 9 := by have h' := qle hR; push_cast at h'; linarith
      left; constructor <;> linarith
    · have h1 : (10 / 9 : ℝ) ≤ u := by have h' := qle hR1; push_cast at h'; linarith
      have h2 : (w : ℝ) ≤ 17 / 9 := by have h' := qle hR2; push_cast at h'; linarith
      right; constructor <;> linarith
  · exact boxesOK_sound hpos u w (by linarith) huw (clamp bs) 0 (clamp_InB hz hpos hB) hall t ht1 ht2 j
      (Nat.zero_le j) (by rw [clamp_length]; omega)

/-! ## free runners (rule F for one, two, three runners) -/

lemma bad_scaled {c w t : ℝ} (hc : 0 < c) (hw : 0 < w) (h : nd (t * w) < 1 / 9) : Bad (c / w) 0 (c * t) := by
  obtain ⟨k, hk⟩ := nd_lt_iff.1 h
  refine ⟨k, ?_⟩
  have hcw : 0 < c / w := div_pos hc hw
  have e : c * t - 0 - (k : ℝ) * (c / w) = c / w * (t * w - k) := by
    first | (field_simp; ring) | field_simp
  rw [e, abs_mul, abs_of_pos hcw]
  have := mul_lt_mul_of_pos_left hk hcw
  linarith

lemma good_scaled {c w t : ℝ} (hc : 0 < c) (hw : 0 < w) (h : ¬ Bad (c / w) 0 (c * t)) :
    1 / 9 ≤ nd (t * w) := by
  by_contra hh; push_neg at hh; exact h (bad_scaled hc hw hh)

lemma div_bounds {v A B y : ℝ} (hv : 0 < v) (h1 : v * A ≤ y) (h2 : y ≤ v * B) : A ≤ y / v ∧ y / v ≤ B := by
  constructor
  · rw [le_div_iff₀ hv]; linarith [mul_comm A v]
  · rw [div_le_iff₀ hv]; linarith [mul_comm B v]

lemma freeF1 {v w A B : ℝ} (hv : 0 < v) (hvw : v ≤ w) (hlen : 2 / 9 ≤ v * (B - A)) :
    ∃ t, A ≤ t ∧ t ≤ B ∧ 1 / 9 ≤ nd (t * w) := by
  have hw : 0 < w := lt_of_lt_of_le hv hvw
  have hp : 0 < v / w := div_pos hv hw
  have hp1 : v / w ≤ 1 := (div_le_one hw).2 hvw
  have e : v * (B - A) = v * B - v * A := by ring
  by_contra hc
  push_neg at hc
  obtain ⟨L, -, h1, h2⟩ := one_runner (θ := 0) (u := v * A) (w := v * B) hp (by linarith)
    (fun y hy1 hy2 => by
      have hy : v * (y / v) = y := by field_simp
      have hb := div_bounds hv hy1 hy2
      have := bad_scaled hv hw (hc (y / v) hb.1 hb.2)
      rwa [hy] at this)
  linarith

lemma cov2 {v w1 w2 A B : ℝ} (hv : 0 < v) (h1 : v ≤ w1) (h12 : w1 ≤ w2) (hAB : A ≤ B)
    (hcov : ∀ t, A ≤ t → t ≤ B → nd (t * w1) < 1 / 9 ∨ nd (t * w2) < 1 / 9) : v * (B - A) < 4 / 9 := by
  have hw1 : 0 < w1 := lt_of_lt_of_le hv h1
  have hw2 : 0 < w2 := lt_of_lt_of_le hw1 h12
  have hq : 0 < v / w2 := div_pos hv hw2
  have hqp : v / w2 ≤ v / w1 := by
    rw [div_le_div_iff₀ hw2 hw1]; exact mul_le_mul_of_nonneg_left h12 hv.le
  have hp1 : v / w1 ≤ 1 := (div_le_one hw1).2 h1
  have := two_bound (θ := 0) (φ := 0) (u := v * A) (w := v * B) hq hqp
    (mul_le_mul_of_nonneg_left hAB hv.le) (fun y hy1 hy2 => by
      have hy : v * (y / v) = y := by field_simp
      have hb := div_bounds hv hy1 hy2
      rcases hcov (y / v) hb.1 hb.2 with h | h
      · left; have := bad_scaled hv hw1 h; rwa [hy] at this
      · right; have := bad_scaled hv hw2 h; rwa [hy] at this)
  have e : v * (B - A) = v * B - v * A := by ring
  rw [e]
  have : 4 * (v / w1) / 9 ≤ 4 / 9 := by linarith
  linarith

lemma freeF2 {v w1 w2 A B : ℝ} (hv : 0 < v) (h1 : v ≤ w1) (h2 : v ≤ w2) (hlen : 4 / 9 ≤ v * (B - A)) :
    ∃ t, A ≤ t ∧ t ≤ B ∧ 1 / 9 ≤ nd (t * w1) ∧ 1 / 9 ≤ nd (t * w2) := by
  have hAB : A ≤ B := by
    by_contra h; push_neg at h
    have := mul_neg_of_pos_of_neg hv (sub_neg.2 h); linarith
  by_contra hc
  have hcov : ∀ t, A ≤ t → t ≤ B → nd (t * w1) < 1 / 9 ∨ nd (t * w2) < 1 / 9 := by
    intro t ht1 ht2
    by_contra hh; push_neg at hh
    exact hc ⟨t, ht1, ht2, hh.1, hh.2⟩
  rcases le_total w1 w2 with h12 | h21
  · have := cov2 hv h1 h12 hAB hcov; linarith
  · have := cov2 hv h2 h21 hAB (fun t ht1 ht2 => (hcov t ht1 ht2).symm); linarith

lemma freeF3 {v w0 w1 w2 A B : ℝ} (hv : 0 < v) (h0 : v ≤ w0) (h1 : v ≤ w1) (h2 : v ≤ w2)
    (hlen : 44 / 63 ≤ v * (B - A)) :
    ∃ t, A ≤ t ∧ t ≤ B ∧ 1 / 9 ≤ nd (t * w0) ∧ 1 / 9 ≤ nd (t * w1) ∧ 1 / 9 ≤ nd (t * w2) := by
  have hw0 : 0 < w0 := lt_of_lt_of_le hv h0
  have hw1 : 0 < w1 := lt_of_lt_of_le hv h1
  have hw2 : 0 < w2 := lt_of_lt_of_le hv h2
  have e : v * (B - A) = v * B - v * A := by ring
  obtain ⟨y, hy1, hy2, hy⟩ := three_free ![v / w0, v / w1, v / w2] (fun _ => 0)
    (fun i => by fin_cases i; exacts [div_pos hv hw0, div_pos hv hw1, div_pos hv hw2])
    (fun i => by fin_cases i; exacts [(div_le_one hw0).2 h0, (div_le_one hw1).2 h1, (div_le_one hw2).2 h2])
    (a := v * A) (b := v * B) (by linarith)
  have hy' : v * (y / v) = y := by field_simp
  have hb := div_bounds hv hy1 hy2
  refine ⟨y / v, hb.1, hb.2, ?_, ?_, ?_⟩
  · exact good_scaled hv hw0 (by rw [hy']; exact hy 0)
  · exact good_scaled hv hw1 (by rw [hy']; exact hy 1)
  · exact good_scaled hv hw2 (by rw [hy']; exact hy 2)

/-- the free-top constants of `hk6mchk` (rule F): `m = 0, 1, 2, 3` runners. -/
def fNeed : ℕ → ℚ
  | 0 => 0
  | 1 => 2 / 9
  | 2 => 4 / 9
  | 3 => 10 / 9
  | _ => 1000

lemma fNeed_bounds (k : ℕ) (hk : k ≤ 2) : 0 ≤ fNeed k ∧ fNeed k ≤ 7 / 9 := by
  interval_cases k <;> norm_num [fNeed]

/-- the speeds `z j`, `s ≤ j < 7`, all `≥ v`, have a common good time in every closed interval of
length `≥ fNeed (7 - s) / v`. -/
lemma freeFrom {z : ℕ → ℝ} (s : ℕ) (hs4 : 4 ≤ s) (hs7 : s ≤ 7) {v A B : ℝ} (hv : 0 < v) (hAB : A ≤ B)
    (hlen : (fNeed (7 - s) : ℝ) ≤ v * (B - A)) (hvz : ∀ j, s ≤ j → j < 7 → v ≤ z j) :
    ∃ t, A ≤ t ∧ t ≤ B ∧ ∀ j, s ≤ j → j < 7 → 1 / 9 ≤ nd (t * z j) := by
  interval_cases s
  · norm_num [fNeed] at hlen
    obtain ⟨t, h1, h2, g4, g5, g6⟩ := freeF3 (A := A) (B := B) hv (hvz 4 le_rfl (by norm_num)) (hvz 5 (by norm_num) (by norm_num))
      (hvz 6 (by norm_num) (by norm_num)) (by linarith)
    refine ⟨t, h1, h2, fun j hj1 hj2 => ?_⟩
    interval_cases j <;> assumption
  · norm_num [fNeed] at hlen
    obtain ⟨t, h1, h2, g5, g6⟩ := freeF2 (A := A) (B := B) hv (hvz 5 le_rfl (by norm_num)) (hvz 6 (by norm_num) (by norm_num))
      (by linarith)
    refine ⟨t, h1, h2, fun j hj1 hj2 => ?_⟩
    interval_cases j <;> assumption
  · norm_num [fNeed] at hlen
    obtain ⟨t, h1, h2, g6⟩ := freeF1 (A := A) (B := B) hv (hvz 6 le_rfl (by norm_num)) (by linarith)
    refine ⟨t, h1, h2, fun j hj1 hj2 => ?_⟩
    interval_cases j; assumption
  · exact ⟨A, le_rfl, hAB, fun j h1 h2 => by omega⟩

/-! ## the base runner against one window and one lap (Lemma N; Lemma M is `cp = 0`) -/

def ivl (p q cp : ℚ) (n : ℤ) : ℚ × ℚ := (max ((n + 1 / 9 + cp) / q) (cp / (q - p)), (n + 8 / 9 - cp) / p)

theorem point {p q cp : ℚ} {n : ℤ} {v : ℝ} (hp : (0 : ℚ) < p) (hpq : p ≤ q) (hn : 0 ≤ n) (hcp0 : 0 ≤ cp)
    (hcp7 : cp ≤ 7 / 9) (hprop : cp = 0 ∨ p < q) (hl : ((ivl p q cp n).1 : ℝ) ≤ v)
    (hr : v ≤ ((ivl p q cp n).2 : ℝ)) :
    0 < v ∧ ∃ A B : ℝ, (p : ℝ) ≤ A ∧ A ≤ B ∧ B ≤ q ∧ (cp : ℝ) ≤ v * (B - A) ∧
      ∀ t, A ≤ t → t ≤ B → 1 / 9 ≤ nd (t * v) := by
  simp only [ivl] at hl hr
  push_cast at hl hr
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  have hpqR : (p : ℝ) ≤ q := by exact_mod_cast hpq
  have hqR : (0 : ℝ) < q := by linarith
  have hnR : (0 : ℝ) ≤ n := by exact_mod_cast hn
  have hcp0R : (0 : ℝ) ≤ cp := by exact_mod_cast hcp0
  have hcp7R : (cp : ℝ) ≤ 7 / 9 := by have h' := qle hcp7; push_cast at h'; linarith
  have hl1 : ((n : ℝ) + 1 / 9 + cp) / q ≤ v := le_trans (le_max_left _ _) hl
  have hl2 : (cp : ℝ) / (q - p) ≤ v := le_trans (le_max_right _ _) hl
  have F2 : (n : ℝ) + 1 / 9 + cp ≤ v * q := by rwa [div_le_iff₀ hqR] at hl1
  have F3 : v * p ≤ (n : ℝ) + 8 / 9 - cp := by rwa [le_div_iff₀ hpR] at hr
  have hv : 0 < v := by
    by_contra hc; push_neg at hc
    have := mul_nonpos_of_nonpos_of_nonneg hc hqR.le
    linarith
  have F1 : (cp : ℝ) ≤ v * q - v * p := by
    rcases hprop with h0 | hlt
    · have h0R : (cp : ℝ) = 0 := by exact_mod_cast h0
      have := mul_le_mul_of_nonneg_left hpqR hv.le
      linarith
    · have hlt' : (0 : ℝ) < q - p := by
        have : (p : ℝ) < q := by exact_mod_cast hlt
        linarith
      rw [div_le_iff₀ hlt'] at hl2
      linarith [mul_sub v (q : ℝ) p]
  have e1 : v * (((n : ℝ) + 1 / 9) / v) = n + 1 / 9 := by field_simp
  have e2 : v * (((n : ℝ) + 8 / 9) / v) = n + 8 / 9 := by field_simp
  set A := max (p : ℝ) (((n : ℝ) + 1 / 9) / v) with hA
  set B := min (q : ℝ) (((n : ℝ) + 8 / 9) / v) with hB
  have key : (cp : ℝ) ≤ v * (B - A) := by
    rw [mul_sub]
    rcases le_total (p : ℝ) (((n : ℝ) + 1 / 9) / v) with h1 | h1 <;>
      rcases le_total (q : ℝ) (((n : ℝ) + 8 / 9) / v) with h2 | h2
    · rw [hA, hB, max_eq_right h1, min_eq_left h2]; linarith
    · rw [hA, hB, max_eq_right h1, min_eq_right h2]; linarith
    · rw [hA, hB, max_eq_left h1, min_eq_left h2]; linarith
    · rw [hA, hB, max_eq_left h1, min_eq_right h2]; linarith
  have hAB : A ≤ B := by
    by_contra h; push_neg at h
    have := mul_neg_of_pos_of_neg hv (sub_neg.2 h); linarith
  refine ⟨hv, A, B, le_max_left _ _, hAB, min_le_left _ _, key, fun t ht1 ht2 => ?_⟩
  have g1 : ((n : ℝ) + 1 / 9) / v ≤ t := le_trans (le_max_right _ _) ht1
  have g2 : t ≤ ((n : ℝ) + 8 / 9) / v := le_trans ht2 (min_le_right _ _)
  rw [div_le_iff₀ hv] at g1
  rw [le_div_iff₀ hv] at g2
  exact nd_of_good (k := n) g1 g2

/-! ## covering chains -/

/-- `reach`: every base speed in `[lo, reach)` is already covered; `hi`: the end to reach. -/
def chainOK (W : List (ℚ × ℚ)) (cp hi : ℚ) : ℚ → List (ℕ × ℕ) → Bool
  | reach, [] => decide (hi < reach)
  | reach, (j, n) :: rest =>
    match W[j]? with
    | none => false
    | some w => decide (cp = 0 ∨ w.1 < w.2) && decide ((ivl w.1 w.2 cp n).1 ≤ reach) &&
        (decide (hi ≤ (ivl w.1 w.2 cp n).2) || chainOK W cp hi (ivl w.1 w.2 cp n).2 rest)

def CovR (W : List (ℚ × ℚ)) (cp : ℚ) (x : ℝ) : Prop :=
  ∃ w ∈ W, ∃ n : ℤ, 0 ≤ n ∧ (cp = 0 ∨ w.1 < w.2) ∧ ((ivl w.1 w.2 cp n).1 : ℝ) ≤ x ∧
    x ≤ ((ivl w.1 w.2 cp n).2 : ℝ)

theorem chainOK_sound (W : List (ℚ × ℚ)) (cp hi lo : ℚ) :
    ∀ (ch : List (ℕ × ℕ)) (reach : ℚ), chainOK W cp hi reach ch = true →
      (∀ x : ℝ, (lo : ℝ) ≤ x → x < reach → CovR W cp x) → ∀ x : ℝ, (lo : ℝ) ≤ x → x ≤ hi → CovR W cp x
  | [], reach, h, hI, x, h1, h2 => by
    simp only [chainOK, decide_eq_true_eq] at h
    exact hI x h1 (lt_of_le_of_lt h2 (by exact_mod_cast h))
  | (j, n) :: rest, reach, h, hI, x, h1, h2 => by
    cases hw : W[j]? with
    | none => simp [chainOK, hw] at h
    | some w =>
      simp only [chainOK, hw, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨hprop, hl⟩, hr⟩ := h
      have hmem := List.mem_of_getElem? hw
      have hI' : ∀ x : ℝ, (lo : ℝ) ≤ x → x ≤ ((ivl w.1 w.2 cp n).2 : ℝ) → CovR W cp x := by
        intro x hx1 hx2
        rcases lt_or_ge x reach with hx | hx
        · exact hI x hx1 hx
        · exact ⟨w, hmem, (n : ℤ), by positivity, hprop, le_trans (by exact_mod_cast hl) hx, hx2⟩
      rcases hr with hr | hr
      · exact hI' x h1 (le_trans h2 (by exact_mod_cast hr))
      · exact chainOK_sound W cp hi lo rest _ hr (fun x hx1 hx2 => hI' x hx1 hx2.le) x h1 h2

/-- Lemma M(iii), exact form: a proper window covers every base speed `≥ (9N + 1)/(9q)`. -/
theorem tail_cov (W : List (ℚ × ℚ)) (w : ℚ × ℚ) (hmem : w ∈ W) (hp : 0 < w.1) (hpq : w.1 ≤ w.2) (N : ℕ)
    (hN : 10 * w.1 - 8 * w.2 ≤ 9 * N * (w.2 - w.1)) (x : ℝ)
    (hx : (((9 * N + 1) / (9 * w.2) : ℚ) : ℝ) ≤ x) : CovR W 0 x := by
  obtain ⟨p, q⟩ := w
  simp only at hp hpq hN hx ⊢
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  have hpqR : (p : ℝ) ≤ q := by exact_mod_cast hpq
  have hqR : (0 : ℝ) < q := by linarith
  have hNR : (10 * p - 8 * q : ℝ) ≤ 9 * N * (q - p) := by exact_mod_cast hN
  push_cast at hx
  have hxq : (N : ℝ) + 1 / 9 ≤ x * q := by
    have h9 : 9 * (N : ℝ) + 1 ≤ x * (9 * q) := (div_le_iff₀ (by linarith)).1 hx
    linarith [show x * (9 * q) = 9 * (x * q) by ring]
  have hm1 : (⌊x * q - 1 / 9⌋ : ℝ) ≤ x * q - 1 / 9 := Int.floor_le _
  have hm2 : x * q - 1 / 9 < ⌊x * q - 1 / 9⌋ + 1 := Int.lt_floor_add_one _
  have hNm : (N : ℤ) ≤ ⌊x * q - 1 / 9⌋ := Int.le_floor.2 (by push_cast; linarith)
  have hNmR : (N : ℝ) ≤ ⌊x * q - 1 / 9⌋ := by exact_mod_cast hNm
  have hx0 : 0 < x := by
    by_contra hc; push_neg at hc
    have := mul_nonpos_of_nonpos_of_nonneg hc hqR.le
    have : (0 : ℝ) ≤ N := by positivity
    linarith
  refine ⟨(p, q), hmem, ⌊x * q - 1 / 9⌋, by omega, Or.inl rfl, ?_, ?_⟩
  · simp only [ivl]
    push_cast
    apply max_le
    · rw [div_le_iff₀ hqR]; linarith
    · first | exact hx0.le | (rw [zero_div]; exact hx0.le) | (simp; exact hx0.le)
  · simp only [ivl]
    push_cast
    rw [le_div_iff₀ hpR]
    have k1 : ((⌊x * q - 1 / 9⌋ : ℝ) + 10 / 9) * p ≤ (⌊x * q - 1 / 9⌋ + 8 / 9) * q := by
      nlinarith [mul_le_mul_of_nonneg_right hNmR (sub_nonneg.2 hpqR)]
    have k2 : x * q * p < ((⌊x * q - 1 / 9⌋ : ℝ) + 10 / 9) * p := mul_lt_mul_of_pos_right (by linarith) hpR
    have k3 : x * p * q < ((⌊x * q - 1 / 9⌋ : ℝ) + 8 / 9) * q := by nlinarith
    have k4 := (lt_of_mul_lt_mul_right k3 hqR.le).le
    linarith

/-! ## the sweep leaf (kinds M and N) -/

def baseCheck (bs : List (ℚ × ℚ)) (W : List (ℚ × ℚ)) (ch : List (ℕ × ℕ)) (tj tN : ℕ) : Base → Bool
  | .bd c0 c1 => chainOK W (fNeed (6 - bs.length)) c1 (cc0 bs c0) ch
  | .ub c0 => decide (bs.length = 6) && (match W[tj]? with
      | some w => decide (10 * w.1 - 8 * w.2 ≤ 9 * tN * (w.2 - w.1)) &&
          chainOK W 0 ((9 * tN + 1) / (9 * w.2)) (cc0 bs c0) ch
      | none => false)
  | .no => false

def swCheck (bs : List (ℚ × ℚ)) (b : Base) (W : List (ℚ × ℚ)) (ch : List (ℕ × ℕ)) (tj tN : ℕ) : Bool :=
  decide (4 ≤ bs.length) && decide (bs.length ≤ 6) && W.all (fun w => winOK bs w.1 w.2) &&
    baseCheck bs W ch tj tN b

/-- **Soundness of the sweep leaf** (Lemmas M and N). -/
theorem swCheck_sound (bs : List (ℚ × ℚ)) (b : Base) (W : List (ℚ × ℚ)) (ch : List (ℕ × ℕ)) (tj tN : ℕ)
    (h : swCheck bs b W ch tj tN = true) : NodeSem bs b := by
  simp only [swCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨ha4, ha6⟩, hW⟩, hb⟩ := h
  intro z hz hpos hB hbz
  have hWin : ∀ w ∈ W, winOK bs w.1 w.2 = true := fun w hw => List.all_eq_true.1 hW w hw
  have hlast := lastLo0_le hz hpos hB
  have hcp := fNeed_bounds (6 - bs.length) (by omega)
  have hcov : CovR W (fNeed (6 - bs.length)) (z bs.length) := by
    cases b with
    | bd c0 c1 =>
      simp only [baseCheck] at hb
      have hlo : ((cc0 bs c0 : ℚ) : ℝ) ≤ z bs.length := by
        simp only [cc0]; push_cast; exact max_le hbz.1 hlast
      exact chainOK_sound W _ c1 (cc0 bs c0) ch _ hb (fun x h1 h2 => absurd h2 (not_lt.2 h1)) _ hlo hbz.2
    | ub c0 =>
      simp only [baseCheck, Bool.and_eq_true, decide_eq_true_eq] at hb
      obtain ⟨h6, hb⟩ := hb
      have hlo : ((cc0 bs c0 : ℚ) : ℝ) ≤ z bs.length := by
        simp only [cc0]; push_cast; exact max_le hbz hlast
      have e : fNeed (6 - bs.length) = 0 := by rw [h6]; rfl
      rw [e]
      cases hw : W[tj]? with
      | none => simp [hw] at hb
      | some w =>
        simp only [hw, Bool.and_eq_true, decide_eq_true_eq] at hb
        obtain ⟨hN, hch⟩ := hb
        have hmem := List.mem_of_getElem? hw
        obtain ⟨hu, huw⟩ := winOK_basic (hWin w hmem)
        rcases le_total (z bs.length) ((((9 * tN + 1) / (9 * w.2)) : ℚ) : ℝ) with hx | hx
        · exact chainOK_sound W 0 _ (cc0 bs c0) ch _ hch (fun x h1 h2 => absurd h2 (not_lt.2 h1)) _ hlo hx
        · exact tail_cov W w hmem (by linarith) huw tN hN _ hx
    | no => simp [baseCheck] at hb
  obtain ⟨w, hw, n, hn, hprop, hl, hr⟩ := hcov
  obtain ⟨hu, huw⟩ := winOK_basic (hWin w hw)
  obtain ⟨hv, A, B, hpA, hAB, hBq, hlen, hgood⟩ :=
    point (p := w.1) (q := w.2) (by linarith) huw hn hcp.1 hcp.2 hprop hl hr
  obtain ⟨t, ht1, ht2, hfree⟩ := freeFrom (z := z) (bs.length + 1) (by omega) (by omega) hv hAB
    (by rw [show 7 - (bs.length + 1) = 6 - bs.length by omega]; exact hlen)
    (fun j hj1 _ => hz (by omega))
  have hwin := winOK_sound (hWin w hw) hz hpos hB t (by linarith) (by linarith)
  refine ⟨t, hwin.1, fun j hj => ?_⟩
  rcases lt_trichotomy j bs.length with hj' | rfl | hj'
  · exact hwin.2 j hj'
  · exact hgood t ht1 ht2
  · exact hfree j (by omega) hj

/-! ## F leaf (rule F with `m = 7 - a ≤ 3` free runners), B, E, T -/

def baseLo : Base → Option ℚ
  | .bd c _ => some c
  | .ub c => some c
  | .no => none

lemma baseLo_le {b : Base} {c : ℚ} {x : ℝ} (h : baseLo b = some c) (hb : b.ok x) : (c : ℝ) ≤ x := by
  cases b with
  | bd c0 c1 => simp only [baseLo, Option.some.injEq] at h; subst h; exact hb.1
  | ub c0 => simp only [baseLo, Option.some.injEq] at h; subst h; exact hb
  | no => simp [baseLo] at h

def fCheck (bs : List (ℚ × ℚ)) (b : Base) (u w : ℚ) : Bool :=
  decide (4 ≤ bs.length) && decide (bs.length ≤ 6) && winOK bs u w &&
    (match baseLo b with
     | some c => decide (0 < cc0 bs c) && decide (fNeed (7 - bs.length) ≤ cc0 bs c * (w - u))
     | none => false)

theorem fCheck_sound (bs : List (ℚ × ℚ)) (b : Base) (u w : ℚ) (h : fCheck bs b u w = true) :
    NodeSem bs b := by
  simp only [fCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨ha4, ha6⟩, hwin⟩, hb⟩ := h
  intro z hz hpos hB hbz
  cases hc : baseLo b with
  | none => simp [hc] at hb
  | some c =>
    simp only [hc, Bool.and_eq_true, decide_eq_true_eq] at hb
    obtain ⟨hlo0, hlen⟩ := hb
    have hlo : ((cc0 bs c : ℚ) : ℝ) ≤ z bs.length := by
      simp only [cc0]; push_cast; exact max_le (baseLo_le hc hbz) (lastLo0_le hz hpos hB)
    obtain ⟨hu, huw⟩ := winOK_basic hwin
    have huwR : (u : ℝ) ≤ w := by exact_mod_cast huw
    obtain ⟨t, ht1, ht2, hfree⟩ := freeFrom (z := z) bs.length ha4 (by omega) (v := ((cc0 bs c : ℚ) : ℝ))
      (by exact_mod_cast hlo0) huwR (by exact_mod_cast hlen)
      (fun j hj1 _ => hlo.trans (hz hj1))
    have hw := winOK_sound hwin hz hpos hB t ht1 ht2
    refine ⟨t, hw.1, fun j hj => ?_⟩
    rcases lt_or_ge j bs.length with hj' | hj'
    · exact hw.2 j hj'
    · exact hfree j hj' hj

def eCheck (bs : List (ℚ × ℚ)) (b : Base) : Bool :=
  (clamp bs).any (fun c => decide (c.2 < c.1)) ||
    (match b with
     | .bd _ c1 => decide (c1 < lastLoAux 0 bs)
     | _ => false)

theorem eCheck_sound (bs : List (ℚ × ℚ)) (b : Base) (h : eCheck bs b = true) : NodeSem bs b := by
  intro z hz hpos hB hbz
  exfalso
  simp only [eCheck, Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨c, hc, hlt⟩ | h
  · obtain ⟨j, h1, h2⟩ := InB_mem _ 0 c (clamp_InB hz hpos hB) hc
    have : (c.2 : ℝ) < c.1 := by exact_mod_cast hlt
    linarith
  · cases b with
    | bd c0 c1 =>
      simp only [decide_eq_true_eq] at h
      have h1 : (c1 : ℝ) < lastLoAux 0 bs := by exact_mod_cast h
      have := lastLo0_le hz hpos hB
      linarith [hbz.2]
    | ub _ => simp at h
    | no => simp at h

/-! ## payload decoding (untrusted: soundness holds for every payload) -/

/-- list of naturals: each entry is a 7-bit field `bitlen + 1` followed by `bitlen` bits; `0` = end. -/
def decList : ℕ → ℕ → List ℕ
  | 0, _ => []
  | f + 1, x => if x = 0 then [] else
      (x / 128) % 2 ^ (x % 128 - 1) :: decList f ((x / 128) / 2 ^ (x % 128 - 1))

def parseWins : ℕ → List ℕ → Option (List (ℚ × ℚ) × List ℕ)
  | 0, l => some ([], l)
  | k + 1, a :: b :: c :: d :: l =>
    match parseWins k l with
    | some (W, r) => some (((a : ℚ) / b, (c : ℚ) / d) :: W, r)
    | none => none
  | _ + 1, _ => none

def parsePairs : List ℕ → List (ℕ × ℕ)
  | a :: b :: l => (a, b) :: parsePairs l
  | _ => []

/-- sweep payload: `[k, (un, ud, wn, wd) × k, tj, tN, j1, n1, j2, n2, …]`. -/
def swLeafCheck (bs : List (ℚ × ℚ)) (b : Base) (pl : ℕ) : Bool :=
  match decList 4096 pl with
  | k :: rest =>
    match parseWins k rest with
    | some (W, tj :: tN :: r) => swCheck bs b W (parsePairs r) tj tN
    | _ => false
  | [] => false

theorem swLeafCheck_sound (bs : List (ℚ × ℚ)) (b : Base) (pl : ℕ) (h : swLeafCheck bs b pl = true) :
    NodeSem bs b := by
  unfold swLeafCheck at h
  split at h
  · split at h
    · exact swCheck_sound _ _ _ _ _ _ h
    · simp at h
  · simp at h

/-- kind M (tag 2): sweep leaf at level 6, bounded or unbounded base. -/
def mCheck : KSt → ℕ → Bool
  | .node bs b, pl => decide (bs.length = 6) && swLeafCheck bs b pl
  | _, _ => false

/-- kind N (tag 3): sweep leaf at levels 4, 5 (bounded base). -/
def nCheck : KSt → ℕ → Bool
  | .node bs b, pl => decide (bs.length = 4 ∨ bs.length = 5) && swLeafCheck bs b pl
  | _, _ => false

/-- kind B (tag 4): level 7, one robust time `t0 = tn/td`, payload `[tn, td]`. -/
def bCheck : KSt → ℕ → Bool
  | .node bs _, pl => decide (bs.length = 7) &&
      (match decList 8 pl with
       | a :: d :: _ => winOK bs ((a : ℚ) / d) ((a : ℚ) / d)
       | _ => false)
  | _, _ => false

/-- kind T (tag 5): exhausted group-descent chain. -/
def tCheck : KSt → ℕ → Bool
  | .gch bs _ _ r, _ => decide (7 < bs.length + r)
  | _, _ => false

/-- kind E (tag 6): empty node. -/
def eCheckK : KSt → ℕ → Bool
  | .node bs b, _ => eCheck bs b
  | _, _ => false

/-- kind F (tag 7): free-top rule, payload `[un, ud, wn, wd]`. -/
def fCheckK : KSt → ℕ → Bool
  | .node bs b, pl =>
    match decList 8 pl with
    | a :: b' :: c :: d :: _ => fCheck bs b ((a : ℚ) / b') ((c : ℚ) / d)
    | _ => false
  | _, _ => false

def mLeaf : Leaf k6Frame where
  check := mCheck
  sound := by
    intro s pl h
    cases s with
    | node bs b =>
      simp only [mCheck, Bool.and_eq_true] at h
      exact swLeafCheck_sound bs b pl h.2
    | gch _ _ _ _ => simp [mCheck] at h

def nLeaf : Leaf k6Frame where
  check := nCheck
  sound := by
    intro s pl h
    cases s with
    | node bs b =>
      simp only [nCheck, Bool.and_eq_true] at h
      exact swLeafCheck_sound bs b pl h.2
    | gch _ _ _ _ => simp [nCheck] at h

def bLeaf : Leaf k6Frame where
  check := bCheck
  sound := by
    intro s pl h
    cases s with
    | node bs b =>
      simp only [bCheck, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨h7, h⟩ := h
      split at h
      · intro z hz hpos hB _
        have := winOK_sound h hz hpos hB _ le_rfl le_rfl
        exact ⟨_, this.1, fun j hj => this.2 j (by omega)⟩
      · simp at h
    | gch _ _ _ _ => simp [bCheck] at h

def tLeaf : Leaf k6Frame where
  check := tCheck
  sound := by
    intro s pl h
    cases s with
    | node bs b => simp [tCheck] at h
    | gch bs p q r =>
      simp only [tCheck, decide_eq_true_eq] at h
      intro s hs1 hs2
      omega

def eLeaf : Leaf k6Frame where
  check := eCheckK
  sound := by
    intro s pl h
    cases s with
    | node bs b => exact eCheck_sound bs b h
    | gch _ _ _ _ => simp [eCheckK] at h

def fLeaf : Leaf k6Frame where
  check := fCheckK
  sound := by
    intro s pl h
    cases s with
    | node bs b =>
      simp only [fCheckK] at h
      split at h
      · exact fCheck_sound bs b _ _ h
      · simp at h
    | gch _ _ _ _ => simp [fCheckK] at h

/-- leaf kinds, tags `2 … 7`: M, N, B, T, E, F. -/
def k6Leaves : List (Leaf k6Frame) := [mLeaf, nLeaf, bLeaf, tLeaf, eLeaf, fLeaf]

/-- token stream: `0` = end; a token is a 4-bit field `tag + 1`, a 20-bit payload length `ℓ`, `ℓ` payload bits. -/
def nextTok (s : ℕ) : Option (ℕ × ℕ × ℕ) :=
  if s = 0 then none else
  if s % 16 = 0 then none else
  some (s % 16 - 1, (s / 16 / 2 ^ 20) % 2 ^ ((s / 16) % 2 ^ 20), (s / 16 / 2 ^ 20) / 2 ^ ((s / 16) % 2 ^ 20))

/-- **Soundness of the K = 6 walker** with leaf kinds M, N, B, T, E, F (any decoder, any fuel). -/
theorem k6_chk_sound (H : List KSt) (next : ℕ → Option (ℕ × ℕ × ℕ)) (fuel : ℕ) (root : KSt) (c : ℕ)
    (h : chk k6Frame k6Leaves H next fuel root c = true) (hH : ∀ x ∈ H, KSem x) : KSem root :=
  chk_sound k6Frame _ H next fuel root c h hH

/-- the zone statement of a certificate header `H z1lo z1hi z2lo z2hi c0`. -/
theorem header_sound (z1lo z1hi z2lo z2hi c0 : ℚ) (h : KSem (.node [(z1lo, z1hi), (z2lo, z2hi)] (.ub c0)))
    (z : ℕ → ℝ) (hz : Monotone z) (hpos : ∀ i, 0 ≤ z i) (h1 : (z1lo : ℝ) ≤ z 0 ∧ z 0 ≤ z1hi)
    (h2 : (z2lo : ℝ) ≤ z 1 ∧ z 1 ≤ z2hi) (h3 : (c0 : ℝ) ≤ z 2) : Lonely z :=
  h z hz hpos ⟨h1, h2, trivial⟩ h3

/-- the zone statement of a 7-field header `H z1lo z1hi z2lo z2hi c0 C3` (root at level 3). -/
theorem header3_sound (z1lo z1hi z2lo z2hi c0 C3 : ℚ)
    (h : KSem (.node [(z1lo, z1hi), (z2lo, z2hi), (c0, C3)] (.ub c0)))
    (z : ℕ → ℝ) (hz : Monotone z) (hpos : ∀ i, 0 ≤ z i) (h1 : (z1lo : ℝ) ≤ z 0 ∧ z 0 ≤ z1hi)
    (h2 : (z2lo : ℝ) ≤ z 1 ∧ z 1 ≤ z2hi) (h3 : (c0 : ℝ) ≤ z 2 ∧ z 2 ≤ C3) : Lonely z :=
  h z hz hpos ⟨h1, h2, h3, trivial⟩ (h3.1.trans (hz (by norm_num)))

end Delta5.K6
