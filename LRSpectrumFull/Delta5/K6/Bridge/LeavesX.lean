import LRSpectrumFull.Delta5.K6.Leaves

/-!
# K6.Bridge.LeavesX: F at levels 3..6 with the sharp constants, and the leaf kinds C and R

(LEAN_K6BRIDGE, Sonnet 5.5, 2026-12-26.)  New file; nothing existing is changed.

* `free4_aux`, `freeF4`: four free runners (arbitrary speeds `≥ v`, zero phase): every closed interval of
  length `≥ 102/(63 v)` contains a common good time (WOW_B Corollary 3, from `three_free`).  Since
  `102/63 < 56/9`, this also gives the old constant `56/9` of `hk6mchk` rule F at level 3.
* `fNeedS` (`0, 2/9, 4/9, 44/63, 102/63`), `freeFromS` (levels `s = 3..7`), `fCheckX` (rule F at `a = 3..6`).
* `cCheck` (leaf C), `rCheck` (leaf R) of `hk6mchk`, UNCONDITIONAL: the hypothesis `St(4;{(1,0)})` of the
  certificates is replaced by `freeF3` (three free runners, window length `7/9 ≥ 44/63`).
* `k6LeavesX`, `k6x_chk_sound`: the walker with tags `2..9` = M, N, B, T, E, F, C, R.
No sorry, no axiom, no native_decide.
-/

open CoveringAtInfinity Delta5.Plan.All Delta5.New.A

namespace Delta5.K6.Bridge
open Delta5.K6

/-! ## four free runners -/

lemma free4_aux {s w1 w2 w3 A B : ℝ} (hs : 0 < s) (h1 : s ≤ w1) (h2 : s ≤ w2) (h3 : s ≤ w3)
    (hlen : 102 / 63 ≤ s * (B - A)) :
    ∃ t, A ≤ t ∧ t ≤ B ∧ 1 / 9 ≤ nd (t * s) ∧ 1 / 9 ≤ nd (t * w1) ∧ 1 / 9 ≤ nd (t * w2) ∧
      1 / 9 ≤ nd (t * w3) := by
  obtain ⟨x, hx⟩ : ∃ x, x = s * A := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = s * B := ⟨_, rfl⟩
  have hxy : 102 / 63 ≤ y - x := by rw [hx, hy]; linarith [mul_sub s B A]
  obtain ⟨n, hn⟩ : ∃ n : ℤ, n = ⌊x⌋ := ⟨_, rfl⟩
  have hn1 : (n : ℝ) ≤ x := by rw [hn]; exact Int.floor_le x
  have hn2 : x < n + 1 := by rw [hn]; exact Int.lt_floor_add_one x
  obtain ⟨k, a, b, hxa, hby, hka, hbk, hba⟩ : ∃ (k : ℤ) (a b : ℝ), x ≤ a ∧ b ≤ y ∧
      (k : ℝ) + 1 / 9 ≤ a ∧ b ≤ (k : ℝ) + 8 / 9 ∧ 44 / 63 ≤ b - a := by
    by_cases hf : x - n ≤ 12 / 63
    · refine ⟨n, max x (n + 1 / 9), n + 8 / 9, le_max_left _ _, by linarith, le_max_right _ _, le_rfl, ?_⟩
      rcases le_total x (n + 1 / 9) with h | h
      · rw [max_eq_right h]; linarith
      · rw [max_eq_left h]; linarith
    · push_neg at hf
      refine ⟨n + 1, n + 10 / 9, min y (n + 17 / 9), by linarith, min_le_left _ _,
        by push_cast; linarith, by push_cast; linarith [min_le_right y ((n : ℝ) + 17 / 9)], ?_⟩
      rcases le_total y (n + 17 / 9) with h | h
      · rw [min_eq_left h]; linarith
      · rw [min_eq_right h]; linarith
  have hlen' : 44 / 63 ≤ s * (b / s - a / s) := by
    have e : s * (b / s - a / s) = b - a := by field_simp
    rw [e]; exact hba
  obtain ⟨t, ht1, ht2, g1, g2, g3⟩ := freeF3 (v := s) (w0 := w1) (w1 := w2) (w2 := w3)
    (A := a / s) (B := b / s) hs h1 h2 h3 hlen'
  have hxA : A ≤ a / s := by
    rw [le_div_iff₀ hs]; have : A * s = x := by rw [hx]; ring
    linarith
  have hbB : b / s ≤ B := by
    rw [div_le_iff₀ hs]; have : B * s = y := by rw [hy]; ring
    linarith
  refine ⟨t, hxA.trans ht1, ht2.trans hbB, ?_, g1, g2, g3⟩
  rw [le_div_iff₀ hs] at ht2
  rw [div_le_iff₀ hs] at ht1
  exact nd_of_good (k := k) (by linarith) (by linarith)

lemma freeF4 {v w0 w1 w2 w3 A B : ℝ} (hv : 0 < v) (h0 : v ≤ w0) (h1 : v ≤ w1) (h2 : v ≤ w2)
    (h3 : v ≤ w3) (hlen : 102 / 63 ≤ v * (B - A)) :
    ∃ t, A ≤ t ∧ t ≤ B ∧ 1 / 9 ≤ nd (t * w0) ∧ 1 / 9 ≤ nd (t * w1) ∧ 1 / 9 ≤ nd (t * w2) ∧
      1 / 9 ≤ nd (t * w3) := by
  have hBA : 0 ≤ B - A := by
    by_contra h; push_neg at h
    have := mul_neg_of_pos_of_neg hv h; linarith
  have key : ∀ s : ℝ, v ≤ s → 102 / 63 ≤ s * (B - A) :=
    fun s hs => le_trans hlen (mul_le_mul_of_nonneg_right hs hBA)
  obtain ⟨m, hm, m0, m1, m2, m3⟩ : ∃ m, (m = w0 ∨ m = w1 ∨ m = w2 ∨ m = w3) ∧ m ≤ w0 ∧ m ≤ w1 ∧
      m ≤ w2 ∧ m ≤ w3 := by
    refine ⟨min (min w0 w1) (min w2 w3), ?_, ?_, ?_, ?_, ?_⟩
    · rcases min_choice (min w0 w1) (min w2 w3) with h | h
      · rcases min_choice w0 w1 with h' | h'
        · left; rw [h, h']
        · right; left; rw [h, h']
      · rcases min_choice w2 w3 with h' | h'
        · right; right; left; rw [h, h']
        · right; right; right; rw [h, h']
    · exact le_trans (min_le_left _ _) (min_le_left _ _)
    · exact le_trans (min_le_left _ _) (min_le_right _ _)
    · exact le_trans (min_le_right _ _) (min_le_left _ _)
    · exact le_trans (min_le_right _ _) (min_le_right _ _)
  rcases hm with h | h | h | h
  · rw [h] at m1 m2 m3
    obtain ⟨t, a1, a2, g0, g1, g2, g3⟩ := free4_aux (lt_of_lt_of_le hv h0) m1 m2 m3 (key _ h0)
    exact ⟨t, a1, a2, g0, g1, g2, g3⟩
  · rw [h] at m0 m2 m3
    obtain ⟨t, a1, a2, g1, g0, g2, g3⟩ := free4_aux (lt_of_lt_of_le hv h1) m0 m2 m3 (key _ h1)
    exact ⟨t, a1, a2, g0, g1, g2, g3⟩
  · rw [h] at m0 m1 m3
    obtain ⟨t, a1, a2, g2, g0, g1, g3⟩ := free4_aux (lt_of_lt_of_le hv h2) m0 m1 m3 (key _ h2)
    exact ⟨t, a1, a2, g0, g1, g2, g3⟩
  · rw [h] at m0 m1 m2
    obtain ⟨t, a1, a2, g3, g0, g1, g2⟩ := free4_aux (lt_of_lt_of_le hv h3) m0 m1 m2 (key _ h3)
    exact ⟨t, a1, a2, g0, g1, g2, g3⟩

/-- sharp free-top constants for `m = 0..4` free runners (the old checker constants `10/9`, `56/9` are larger,
so every certificate leaf accepted with the old constants is accepted with these). -/
def fNeedS : ℕ → ℚ
  | 0 => 0
  | 1 => 2 / 9
  | 2 => 4 / 9
  | 3 => 44 / 63
  | 4 => 102 / 63
  | _ => 1000

lemma fNeedS_le_old (k : ℕ) (hk : k ≤ 3) : fNeedS k ≤ fNeed k := by
  interval_cases k <;> norm_num [fNeedS, fNeed]

lemma fNeedS_four_le : fNeedS 4 ≤ 56 / 9 := by norm_num [fNeedS]

/-- the speeds `z j`, `s ≤ j < 7`, all `≥ v`, have a common good time in every closed interval of
length `≥ fNeedS (7 - s) / v`, for `s = 3, …, 7`. -/
lemma freeFromS {z : ℕ → ℝ} (s : ℕ) (hs3 : 3 ≤ s) (hs7 : s ≤ 7) {v A B : ℝ} (hv : 0 < v)
    (hAB : A ≤ B) (hlen : (fNeedS (7 - s) : ℝ) ≤ v * (B - A)) (hvz : ∀ j, s ≤ j → j < 7 → v ≤ z j) :
    ∃ t, A ≤ t ∧ t ≤ B ∧ ∀ j, s ≤ j → j < 7 → 1 / 9 ≤ nd (t * z j) := by
  interval_cases s
  · norm_num [fNeedS] at hlen
    obtain ⟨t, h1, h2, g3, g4, g5, g6⟩ := freeF4 (A := A) (B := B) hv (hvz 3 le_rfl (by norm_num))
      (hvz 4 (by norm_num) (by norm_num)) (hvz 5 (by norm_num) (by norm_num))
      (hvz 6 (by norm_num) (by norm_num)) (by linarith)
    refine ⟨t, h1, h2, fun j hj1 hj2 => ?_⟩
    interval_cases j <;> assumption
  · norm_num [fNeedS] at hlen
    obtain ⟨t, h1, h2, g4, g5, g6⟩ := freeF3 (A := A) (B := B) hv (hvz 4 le_rfl (by norm_num))
      (hvz 5 (by norm_num) (by norm_num)) (hvz 6 (by norm_num) (by norm_num)) (by linarith)
    refine ⟨t, h1, h2, fun j hj1 hj2 => ?_⟩
    interval_cases j <;> assumption
  · norm_num [fNeedS] at hlen
    obtain ⟨t, h1, h2, g5, g6⟩ := freeF2 (A := A) (B := B) hv (hvz 5 le_rfl (by norm_num))
      (hvz 6 (by norm_num) (by norm_num)) (by linarith)
    refine ⟨t, h1, h2, fun j hj1 hj2 => ?_⟩
    interval_cases j <;> assumption
  · norm_num [fNeedS] at hlen
    obtain ⟨t, h1, h2, g6⟩ := freeF1 (A := A) (B := B) hv (hvz 6 le_rfl (by norm_num)) (by linarith)
    refine ⟨t, h1, h2, fun j hj1 hj2 => ?_⟩
    interval_cases j; assumption
  · exact ⟨A, le_rfl, hAB, fun j h1 h2 => by omega⟩

/-! ## rule F at levels 3..6 -/

def fCheckX (bs : List (ℚ × ℚ)) (b : Base) (u w : ℚ) : Bool :=
  decide (3 ≤ bs.length) && decide (bs.length ≤ 6) && winOK bs u w &&
    (match baseLo b with
     | some c => decide (0 < cc0 bs c) && decide (fNeedS (7 - bs.length) ≤ cc0 bs c * (w - u))
     | none => false)

theorem fCheckX_sound (bs : List (ℚ × ℚ)) (b : Base) (u w : ℚ) (h : fCheckX bs b u w = true) :
    NodeSem bs b := by
  simp only [fCheckX, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨ha3, ha6⟩, hwin⟩, hb⟩ := h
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
    obtain ⟨t, ht1, ht2, hfree⟩ := freeFromS (z := z) bs.length ha3 (by omega)
      (v := ((cc0 bs c : ℚ) : ℝ)) (by exact_mod_cast hlo0) huwR (by exact_mod_cast hlen)
      (fun j hj1 _ => hlo.trans (hz hj1))
    have hw := winOK_sound hwin hz hpos hB t ht1 ht2
    refine ⟨t, hw.1, fun j hj => ?_⟩
    rcases lt_or_ge j bs.length with hj' | hj'
    · exact hw.2 j hj'
    · exact hfree j hj' hj

/-! ## one full lap of the base runner, then the runners above it -/

lemma lapGood {z : ℕ → ℝ} (hz : Monotone z) (a : ℕ) (ha3 : 3 ≤ a) (ha6 : a ≤ 6) (M : ℤ)
    (hx : 0 < z a) :
    ∃ t, ((M : ℝ) + 1 / 9) / z a ≤ t ∧ t ≤ ((M : ℝ) + 8 / 9) / z a ∧ 1 / 9 ≤ nd (t * z a) ∧
      ∀ j, a < j → j < 7 → 1 / 9 ≤ nd (t * z j) := by
  have hAB : ((M : ℝ) + 1 / 9) / z a ≤ ((M : ℝ) + 8 / 9) / z a :=
    div_le_div_of_nonneg_right (by linarith) hx.le
  have hlen : (fNeedS (7 - (a + 1)) : ℝ) ≤ z a * (((M : ℝ) + 8 / 9) / z a - ((M : ℝ) + 1 / 9) / z a) := by
    have e : z a * (((M : ℝ) + 8 / 9) / z a - ((M : ℝ) + 1 / 9) / z a) = 7 / 9 := by
      first | (field_simp; ring) | field_simp
    rw [e, show 7 - (a + 1) = 6 - a by omega]
    have h : fNeedS (6 - a) ≤ (7 / 9 : ℚ) := by interval_cases a <;> norm_num [fNeedS]
    have h' := qle h
    push_cast at h'
    linarith
  obtain ⟨t, h1, h2, hfree⟩ := freeFromS (z := z) (a + 1) (by omega) (by omega) hx hAB hlen
    (fun j hj _ => hz (by omega))
  refine ⟨t, h1, h2, ?_, fun j hj1 hj2 => hfree j (by omega) hj2⟩
  rw [div_le_iff₀ hx] at h1
  rw [le_div_iff₀ hx] at h2
  exact nd_of_good (k := M) h1 h2

/-! ## leaf C -/

def cCheck (bs : List (ℚ × ℚ)) (b : Base) (mm : ℕ) : Bool :=
  decide (3 ≤ bs.length) && decide (bs.length ≤ 6) &&
    (match b with
     | .bd c0 c1 => decide (0 < cc0 bs c0) &&
         winOK bs ((9 * (mm : ℚ) + 1) / (9 * c1)) ((9 * (mm : ℚ) + 8) / (9 * cc0 bs c0))
     | _ => false)

theorem cCheck_sound (bs : List (ℚ × ℚ)) (b : Base) (mm : ℕ) (h : cCheck bs b mm = true) :
    NodeSem bs b := by
  intro z hz hpos hB hbz
  cases b with
  | bd c0 c1 =>
    simp only [cCheck, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨ha3, ha6⟩, hc0, hwin⟩ := h
    have hlo : ((cc0 bs c0 : ℚ) : ℝ) ≤ z bs.length := by
      simp only [cc0]; push_cast; exact max_le hbz.1 (lastLo0_le hz hpos hB)
    have hc0R : (0 : ℝ) < (cc0 bs c0 : ℚ) := by exact_mod_cast hc0
    have hx : 0 < z bs.length := lt_of_lt_of_le hc0R hlo
    have hq : z bs.length ≤ (c1 : ℝ) := hbz.2
    have hq0 : (0 : ℝ) < c1 := lt_of_lt_of_le hx hq
    obtain ⟨t, h1, h2, hgb, hfree⟩ := lapGood hz bs.length ha3 ha6 (mm : ℤ) hx
    have hmm : (0 : ℝ) ≤ mm := Nat.cast_nonneg mm
    have hu : (((9 * (mm : ℚ) + 1) / (9 * c1) : ℚ) : ℝ) ≤ (((mm : ℤ) : ℝ) + 1 / 9) / z bs.length := by
      push_cast
      rw [div_le_div_iff₀ (by positivity) hx]
      nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 9 * mm + 1) (sub_nonneg.2 hq)]
    have hv : (((mm : ℤ) : ℝ) + 8 / 9) / z bs.length ≤ (((9 * (mm : ℚ) + 8) / (9 * cc0 bs c0) : ℚ) : ℝ) := by
      push_cast
      rw [div_le_div_iff₀ hx (by positivity)]
      push_cast at hlo
      nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 9 * mm + 8) (sub_nonneg.2 hlo)]
    have hw := winOK_sound hwin hz hpos hB t (le_trans hu h1) (le_trans h2 hv)
    refine ⟨t, hw.1, fun j hj => ?_⟩
    rcases lt_trichotomy j bs.length with hj' | rfl | hj'
    · exact hw.2 j hj'
    · exact hgb
    · exact hfree j hj' hj
  | ub _ => simp [cCheck] at h
  | no => simp [cCheck] at h

/-! ## leaf R -/

def rCheck (bs : List (ℚ × ℚ)) (b : Base) (tn td : ℕ) : Bool :=
  decide (3 ≤ bs.length) && decide (bs.length ≤ 6) &&
    (match b with
     | .ub c0 => decide (0 < cc0 bs c0) &&
         winOK bs ((tn : ℚ) / td) ((tn : ℚ) / td + 17 / (9 * cc0 bs c0))
     | _ => false)

theorem rCheck_sound (bs : List (ℚ × ℚ)) (b : Base) (tn td : ℕ) (h : rCheck bs b tn td = true) :
    NodeSem bs b := by
  intro z hz hpos hB hbz
  cases b with
  | ub c0 =>
    simp only [rCheck, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨ha3, ha6⟩, hc0, hwin⟩ := h
    have hlo : ((cc0 bs c0 : ℚ) : ℝ) ≤ z bs.length := by
      simp only [cc0]; push_cast; exact max_le hbz (lastLo0_le hz hpos hB)
    have hc0R : (0 : ℝ) < (cc0 bs c0 : ℚ) := by exact_mod_cast hc0
    have hx : 0 < z bs.length := lt_of_lt_of_le hc0R hlo
    obtain ⟨T, hT⟩ : ∃ T : ℝ, T = (tn : ℝ) / td := ⟨_, rfl⟩
    have hT0 : 0 ≤ T := by rw [hT]; positivity
    obtain ⟨M, hM⟩ : ∃ M : ℤ, M = ⌈z bs.length * T - 1 / 9⌉ := ⟨_, rfl⟩
    have hM1 : z bs.length * T - 1 / 9 ≤ (M : ℝ) := by rw [hM]; exact Int.le_ceil _
    have hM2 : (M : ℝ) < z bs.length * T - 1 / 9 + 1 := by rw [hM]; exact Int.ceil_lt_add_one _
    obtain ⟨t, h1, h2, hgb, hfree⟩ := lapGood hz bs.length ha3 ha6 M hx
    have hu : T ≤ ((M : ℝ) + 1 / 9) / z bs.length := by
      rw [le_div_iff₀ hx]; linarith [mul_comm T (z bs.length)]
    have hq : (17 : ℝ) / 9 ≤ 17 / (9 * (cc0 bs c0 : ℚ)) * z bs.length := by
      have e : (17 : ℝ) / (9 * (cc0 bs c0 : ℚ)) * (cc0 bs c0 : ℚ) = 17 / 9 := by field_simp
      calc (17 : ℝ) / 9 = 17 / (9 * (cc0 bs c0 : ℚ)) * (cc0 bs c0 : ℚ) := e.symm
        _ ≤ 17 / (9 * (cc0 bs c0 : ℚ)) * z bs.length :=
          mul_le_mul_of_nonneg_left hlo (by positivity)
    have hv : ((M : ℝ) + 8 / 9) / z bs.length ≤ T + 17 / (9 * (cc0 bs c0 : ℚ)) := by
      rw [div_le_iff₀ hx]
      have e : (T + 17 / (9 * (cc0 bs c0 : ℚ))) * z bs.length =
          T * z bs.length + 17 / (9 * (cc0 bs c0 : ℚ)) * z bs.length := by ring
      rw [e]; nlinarith [mul_comm T (z bs.length)]
    have hwin' : winOK bs ((tn : ℚ) / td) ((tn : ℚ) / td + 17 / (9 * cc0 bs c0)) = true := hwin
    have hw := winOK_sound hwin' hz hpos hB t (by push_cast; rw [← hT]; exact le_trans hu h1)
      (by push_cast at *; rw [← hT]; exact le_trans h2 hv)
    refine ⟨t, hw.1, fun j hj => ?_⟩
    rcases lt_trichotomy j bs.length with hj' | rfl | hj'
    · exact hw.2 j hj'
    · exact hgb
    · exact hfree j hj' hj
  | bd _ _ => simp [rCheck] at h
  | no => simp [rCheck] at h

/-! ## leaf kinds and the walker with C, R, and F at levels 3..6 -/

def fCheckKX : KSt → ℕ → Bool
  | .node bs b, pl =>
    match decList 8 pl with
    | a :: b' :: c :: d :: _ => fCheckX bs b ((a : ℚ) / b') ((c : ℚ) / d)
    | _ => false
  | _, _ => false

def cCheckK : KSt → ℕ → Bool
  | .node bs b, pl =>
    match decList 8 pl with
    | mm :: _ => cCheck bs b mm
    | _ => false
  | _, _ => false

def rCheckK : KSt → ℕ → Bool
  | .node bs b, pl =>
    match decList 8 pl with
    | tn :: td :: _ => rCheck bs b tn td
    | _ => false
  | _, _ => false

def fLeafX : Leaf k6Frame where
  check := fCheckKX
  sound := by
    intro s pl h
    cases s with
    | node bs b =>
      simp only [fCheckKX] at h
      split at h
      · exact fCheckX_sound bs b _ _ h
      · simp at h
    | gch _ _ _ _ => simp [fCheckKX] at h

def cLeaf : Leaf k6Frame where
  check := cCheckK
  sound := by
    intro s pl h
    cases s with
    | node bs b =>
      simp only [cCheckK] at h
      split at h
      · exact cCheck_sound bs b _ h
      · simp at h
    | gch _ _ _ _ => simp [cCheckK] at h

def rLeaf : Leaf k6Frame where
  check := rCheckK
  sound := by
    intro s pl h
    cases s with
    | node bs b =>
      simp only [rCheckK] at h
      split at h
      · exact rCheck_sound bs b _ _ h
      · simp at h
    | gch _ _ _ _ => simp [rCheckK] at h

/-- leaf kinds, tags `2 … 9`: M, N, B, T, E, F (levels 3..6, sharp constants), C, R. -/
def k6LeavesX : List (Leaf k6Frame) := [mLeaf, nLeaf, bLeaf, tLeaf, eLeaf, fLeafX, cLeaf, rLeaf]

/-- **Soundness of the extended K = 6 walker** (any decoder, any fuel; no hypothesis on `St`). -/
theorem k6x_chk_sound (H : List KSt) (next : ℕ → Option (ℕ × ℕ × ℕ)) (fuel : ℕ) (root : KSt) (c : ℕ)
    (h : chk k6Frame k6LeavesX H next fuel root c = true) (hH : ∀ x ∈ H, KSem x) : KSem root :=
  chk_sound k6Frame _ H next fuel root c h hH

end Delta5.K6.Bridge

#print axioms Delta5.K6.Bridge.freeF4
#print axioms Delta5.K6.Bridge.freeFromS
#print axioms Delta5.K6.Bridge.fCheckX_sound
#print axioms Delta5.K6.Bridge.cCheck_sound
#print axioms Delta5.K6.Bridge.rCheck_sound
#print axioms Delta5.K6.Bridge.k6x_chk_sound
