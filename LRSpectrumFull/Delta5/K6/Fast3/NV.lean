import LRSpectrumFull.Delta5.K6.Fast3.NT

/-!
# Delta5.K6.Fast3.NV: the V leaf (virtual windows, FABLE_K6 Lemma V) (LEAN_K6LEAVES2, 2026-12-26)

Node: `a = 5` tracked boxes `bs`, base `z 5 ∈ [c0, c1]` (`bd c0 c1`), and the next speed `y = z 6 ≥ z 5`.
`al = cc0N bs c0 / SC` (lower end of the piece), `be = c1 / SC`.  Given a window `[p, q]` of `Gamma(bs)` and a lap
`n ≥ 0` that is ADMISSIBLE for the piece (`p * be ≤ n + 8/9`, `n + 1/9 ≤ q * al`), the virtual window is
`[U, W]` with `U = max(p, (n + 1/9)/al)`, `W = min(q, (n + 8/9)/be)` (`U > W` allowed).

For `y` with `(m + 1/9) / W ≤ y ≤ (m + 8/9) / U` (one lap `m ≥ 0` of the virtual window; this is exactly the
complement of `Bad+(U, W)` of PROOFS sec. 2) there is a time `t ∈ [p, q]` with `x t ∈ [n + 1/9, n + 8/9]` and
`y t ∈ [m + 1/9, m + 8/9]` for EVERY `x ∈ [al, be]` (`vmain`, a direct max/min argument; it needs no
"fragment" construction).  So the leaf is the `chainN` sweep over the list of virtual windows, with the tail
`tail_cov`, exactly as in `Fast.baseCheckN` (case `ub`, `cp = 0`).

No hypothesis beyond the node is used: the windows are checked by `winD` (Gamma), the admissibility, positivity of
`al`, `c1` and the chain by `Nat` arithmetic.  The payload reader is untrusted (`vCheckL` is sound for all lists).
-/

open CoveringAtInfinity Delta5.Plan.All Delta5.K6 Delta5.K6.Fast Delta5.K6.Fast2 Delta5.New.A

namespace Delta5.K6.Fast3

/-! ## integer virtual windows -/

/-- `U = max (a/b) ((9n+1) SC / (9 alN))` as a fraction -/
def uPair (alN a b n : ℕ) : ℕ × ℕ :=
  if Nat.ble (Nat.mul (Nat.mul (9 * n + 1) SC) b) (Nat.mul a (9 * alN)) = true then (a, b)
  else (Nat.mul (9 * n + 1) SC, 9 * alN)

/-- `W = min (c/d) ((9n+8) SC / (9 beN))` as a fraction -/
def wPair (beN c d n : ℕ) : ℕ × ℕ :=
  if Nat.ble (Nat.mul c (9 * beN)) (Nat.mul (Nat.mul (9 * n + 8) SC) d) = true then (c, d)
  else (Nat.mul (9 * n + 8) SC, 9 * beN)

def vwinN (alN beN : ℕ) (w : ℕ × ℕ × ℕ × ℕ) (n : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  ((uPair alN w.1 w.2.1 n).1, (uPair alN w.1 w.2.1 n).2, (wPair beN w.2.2.1 w.2.2.2 n).1,
    (wPair beN w.2.2.1 w.2.2.2 n).2)

def admN (alN beN : ℕ) (w : ℕ × ℕ × ℕ × ℕ) (n : ℕ) : Bool :=
  Nat.ble (Nat.mul (Nat.mul 9 w.1) beN) (Nat.mul (Nat.mul (9 * n + 8) w.2.1) SC) &&
    Nat.ble (Nat.mul (Nat.mul (9 * n + 1) w.2.2.2) SC) (Nat.mul (Nat.mul 9 w.2.2.1) alN)

lemma uPair_props {alN a b n : ℕ} (ha : 0 < a) (hb : 0 < b) (hal : 0 < alN) :
    0 < (uPair alN a b n).1 ∧ 0 < (uPair alN a b n).2 ∧
    (a : ℚ) / b ≤ ((uPair alN a b n).1 : ℚ) / (uPair alN a b n).2 ∧
    (n : ℚ) + 1 / 9 ≤ (((uPair alN a b n).1 : ℚ) / (uPair alN a b n).2) * tq alN := by
  have hS := SC_posQ
  have hbq : (0 : ℚ) < b := by exact_mod_cast hb
  have haq : (0 : ℚ) < a := by exact_mod_cast ha
  have halq : (0 : ℚ) < alN := by exact_mod_cast hal
  unfold uPair
  simp only [Nat.mul_eq]
  split_ifs with h
  · simp only [Nat.ble_eq] at h
    refine ⟨ha, hb, le_rfl, ?_⟩
    unfold tq
    rw [div_mul_div_comm, le_div_iff₀ (by positivity)]
    have : (((9 * n + 1) * SC * b : ℕ) : ℚ) ≤ ((a * (9 * alN) : ℕ) : ℚ) := by exact_mod_cast h
    push_cast at this
    nlinarith
  · simp only [Nat.ble_eq, not_le] at h
    refine ⟨Nat.mul_pos (by omega) SC_pos, by omega, ?_, ?_⟩
    · have : (a * (9 * alN) : ℚ) < ((9 * n + 1) * SC * b : ℚ) := by exact_mod_cast h
      push_cast
      rw [div_le_div_iff₀ hbq (by positivity)]
      nlinarith
    · refine le_of_eq ?_
      unfold tq
      push_cast
      first | (field_simp; done) | (field_simp; ring)

lemma wPair_props {beN c d n : ℕ} (hc : 0 < c) (hd : 0 < d) (hbe : 0 < beN) :
    0 < (wPair beN c d n).1 ∧ 0 < (wPair beN c d n).2 ∧
    ((wPair beN c d n).1 : ℚ) / (wPair beN c d n).2 ≤ (c : ℚ) / d ∧
    (((wPair beN c d n).1 : ℚ) / (wPair beN c d n).2) * tq beN ≤ (n : ℚ) + 8 / 9 := by
  have hS := SC_posQ
  have hdq : (0 : ℚ) < d := by exact_mod_cast hd
  have hcq : (0 : ℚ) < c := by exact_mod_cast hc
  have hbeq : (0 : ℚ) < beN := by exact_mod_cast hbe
  unfold wPair
  simp only [Nat.mul_eq]
  split_ifs with h
  · simp only [Nat.ble_eq] at h
    refine ⟨hc, hd, le_rfl, ?_⟩
    unfold tq
    rw [div_mul_div_comm, div_le_iff₀ (by positivity)]
    have : ((c * (9 * beN) : ℕ) : ℚ) ≤ (((9 * n + 8) * SC * d : ℕ) : ℚ) := by exact_mod_cast h
    push_cast at this
    nlinarith
  · simp only [Nat.ble_eq, not_le] at h
    refine ⟨Nat.mul_pos (by omega) SC_pos, by omega, ?_, ?_⟩
    · have : (((9 * n + 8) * SC * d : ℕ) : ℚ) < ((c * (9 * beN) : ℕ) : ℚ) := by exact_mod_cast h
      push_cast at this ⊢
      rw [div_le_div_iff₀ (by positivity) hdq]
      nlinarith
    · refine le_of_eq ?_
      unfold tq
      push_cast
      first | (field_simp; done) | (field_simp; ring)

/-! ## the real-analytic core -/

lemma vmain {x y al be p q U W : ℝ} {n : ℕ} {m : ℤ} (hal0 : 0 < al) (hxal : al ≤ x) (hxbe : x ≤ be)
    (hxy : x ≤ y) (hp : 0 < p) (hpq : p ≤ q) (hW0 : 0 < W) (hpU : p ≤ U) (hU : (n : ℝ) + 1 / 9 ≤ U * al)
    (hWq : W ≤ q) (hW : W * be ≤ (n : ℝ) + 8 / 9) (hadm1 : p * be ≤ (n : ℝ) + 8 / 9)
    (hadm2 : (n : ℝ) + 1 / 9 ≤ q * al) (hy1 : (m : ℝ) + 1 / 9 ≤ y * W) (hy2 : y * U ≤ (m : ℝ) + 8 / 9) :
    ∃ t, p ≤ t ∧ t ≤ q ∧ 1 / 9 ≤ nd (t * x) ∧ 1 / 9 ≤ nd (t * y) := by
  have hx0 : 0 < x := lt_of_lt_of_le hal0 hxal
  have hy0 : 0 < y := lt_of_lt_of_le hx0 hxy
  have hq0 : 0 < q := lt_of_lt_of_le hp hpq
  have hU0 : 0 < U := lt_of_lt_of_le hp hpU
  -- the three lower and three upper bounds
  have hA2U : ((n : ℝ) + 1 / 9) / x ≤ U := by
    rw [div_le_iff₀ hx0]; nlinarith
  have hA2B3 : ((n : ℝ) + 1 / 9) / x ≤ ((m : ℝ) + 8 / 9) / y := by
    rw [div_le_div_iff₀ hx0 hy0]
    have h1 : ((n : ℝ) + 1 / 9) ≤ U * x := le_trans hU (mul_le_mul_of_nonneg_left hxal hU0.le)
    nlinarith
  have hA1B2 : p ≤ ((n : ℝ) + 8 / 9) / x := by
    rw [le_div_iff₀ hx0]
    nlinarith [mul_le_mul_of_nonneg_left hxbe hp.le]
  have hA1B3 : p ≤ ((m : ℝ) + 8 / 9) / y := by
    rw [le_div_iff₀ hy0]
    nlinarith [mul_le_mul_of_nonneg_left hpU hy0.le]
  have hA2B1 : ((n : ℝ) + 1 / 9) / x ≤ q := by
    rw [div_le_iff₀ hx0]
    nlinarith [mul_le_mul_of_nonneg_left hxal hq0.le]
  have hA2B2 : ((n : ℝ) + 1 / 9) / x ≤ ((n : ℝ) + 8 / 9) / x :=
    div_le_div_of_nonneg_right (by linarith) hx0.le
  have hA3B1 : ((m : ℝ) + 1 / 9) / y ≤ q := by
    rw [div_le_iff₀ hy0]
    nlinarith [mul_le_mul_of_nonneg_left hWq hy0.le]
  have hA3B2 : ((m : ℝ) + 1 / 9) / y ≤ ((n : ℝ) + 8 / 9) / x := by
    rw [div_le_div_iff₀ hy0 hx0]
    have h1 : y * W * x ≤ y * W * be := mul_le_mul_of_nonneg_left hxbe (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left hW hy0.le]
  have hA3B3 : ((m : ℝ) + 1 / 9) / y ≤ ((m : ℝ) + 8 / 9) / y :=
    div_le_div_of_nonneg_right (by linarith) hy0.le
  refine ⟨max p (max (((n : ℝ) + 1 / 9) / x) (((m : ℝ) + 1 / 9) / y)), le_max_left _ _, ?_, ?_, ?_⟩
  · exact max_le hpq (max_le hA2B1 hA3B1)
  · -- nd (t x)
    have h1 : ((n : ℝ) + 1 / 9) / x ≤ max p (max (((n : ℝ) + 1 / 9) / x) (((m : ℝ) + 1 / 9) / y)) :=
      le_trans (le_max_left _ _) (le_max_right _ _)
    have h2 : max p (max (((n : ℝ) + 1 / 9) / x) (((m : ℝ) + 1 / 9) / y)) ≤ ((n : ℝ) + 8 / 9) / x :=
      max_le hA1B2 (max_le hA2B2 hA3B2)
    rw [div_le_iff₀ hx0] at h1
    rw [le_div_iff₀ hx0] at h2
    exact nd_of_good (k := (n : ℤ)) (by push_cast; linarith) (by push_cast; linarith)
  · have h1 : ((m : ℝ) + 1 / 9) / y ≤ max p (max (((n : ℝ) + 1 / 9) / x) (((m : ℝ) + 1 / 9) / y)) :=
      le_trans (le_max_right _ _) (le_max_right _ _)
    have h2 : max p (max (((n : ℝ) + 1 / 9) / x) (((m : ℝ) + 1 / 9) / y)) ≤ ((m : ℝ) + 8 / 9) / y :=
      max_le hA1B3 (max_le hA2B3 hA3B3)
    rw [div_le_iff₀ hy0] at h1
    rw [le_div_iff₀ hy0] at h2
    exact nd_of_good (k := m) (by linarith) (by linarith)

/-! ## the check -/

lemma winOKN_pos {bs : List (ℕ × ℕ)} {a b c d : ℕ} (h : winOKN bs a b c d = true) :
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d := by
  simp only [winOKN, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hb, hd⟩, h1⟩, h2⟩, _⟩, _⟩ := h
  have ha : 0 < a := by omega
  refine ⟨ha, hb, ?_, hd⟩
  by_contra hc
  have : c = 0 := by omega
  subst this
  have := Nat.mul_pos ha hd
  omega

def vwOf (alN beN : ℕ) (W : List (ℕ × ℕ × ℕ × ℕ)) (e : ℕ × ℕ) : Option (ℕ × ℕ × ℕ × ℕ) :=
  (W[e.1]?).map (fun w => vwinN alN beN w e.2)

def admOf (alN beN : ℕ) (W : List (ℕ × ℕ × ℕ × ℕ)) (e : ℕ × ℕ) : Bool :=
  match W[e.1]? with
  | some w => admN alN beN w e.2
  | none => false

/-- the V leaf on lists: windows `W`, admissible pairs `vp = (window, lap)`, tail pair `tj`/`tN`, chain `ch` over
the virtual windows (indices into `vp`, lap `m`) -/
def vCheckL (bs : List (ℕ × ℕ)) (b : NBase) (W : List (ℕ × ℕ × ℕ × ℕ)) (vp : List (ℕ × ℕ)) (tj tN : ℕ)
    (ch : List (ℕ × ℕ)) : Bool :=
  match b with
  | .bd c0 c1 =>
    Nat.beq bs.length 5 && Nat.ble 1 (cc0N bs c0) && Nat.ble (cc0N bs c0) c1 &&
      (let cl := clampN 0 bs; W.all (fun w => winD cl w.1 w.2.1 w.2.2.1 w.2.2.2)) &&
      vp.all (admOf (cc0N bs c0) c1 W) &&
      (match (vp.filterMap (vwOf (cc0N bs c0) c1 W))[tj]? with
       | some (a, b', c, d) => Nat.ble 1 b' && Nat.ble 1 c && Nat.ble 1 d &&
           Nat.ble (Nat.mul (Nat.mul (10 + 9 * tN) a) d) (Nat.mul (Nat.mul (8 + 9 * tN) c) b') &&
           chainN (vp.filterMap (vwOf (cc0N bs c0) c1 W)) 0 ((9 * tN + 1) * d) (9 * c) (cc0N bs c0) SC ch
       | none => false)
  | _ => false

lemma mem_vw {alN beN : ℕ} {W : List (ℕ × ℕ × ℕ × ℕ)} {vp : List (ℕ × ℕ)} {v : ℕ × ℕ × ℕ × ℕ}
    (hall : vp.all (admOf alN beN W) = true) (hv : v ∈ vp.filterMap (vwOf alN beN W)) :
    ∃ e ∈ vp, ∃ w, W[e.1]? = some w ∧ admN alN beN w e.2 = true ∧ v = vwinN alN beN w e.2 := by
  obtain ⟨e, he, hf⟩ := List.mem_filterMap.1 hv
  have hadm := List.all_eq_true.1 hall e he
  unfold vwOf at hf
  cases hw : W[e.1]? with
  | none => simp [hw] at hf
  | some w =>
    simp only [hw, Option.map_some, Option.some.injEq] at hf
    simp only [admOf, hw] at hadm
    exact ⟨e, he, w, hw, hadm, hf.symm⟩

/-- **Soundness of the V leaf** (any lists). -/
theorem vCheckL_sound (bs : List (ℕ × ℕ)) (b : NBase) (W : List (ℕ × ℕ × ℕ × ℕ)) (vp : List (ℕ × ℕ))
    (tj tN : ℕ) (ch : List (ℕ × ℕ)) (h : vCheckL bs b W vp tj tN ch = true) :
    NodeSem (bs.map bq) (toBase b) := by
  cases b with
  | no => simp [vCheckL] at h
  | ub _ => simp [vCheckL] at h
  | bd c0 c1 =>
    simp only [vCheckL, Bool.and_eq_true, Nat.ble_eq] at h
    obtain ⟨⟨⟨⟨⟨h5, hal1⟩, halbe⟩, hW⟩, hadm⟩, hv⟩ := h
    have h5' : bs.length = 5 := Nat.eq_of_beq_eq_true h5
    have hWv : ∀ w ∈ W, winOKN bs w.1 w.2.1 w.2.2.1 w.2.2.2 = true :=
      fun w hw => winD_imp (List.all_eq_true.1 hW w hw)
    cases hVt : (vp.filterMap (vwOf (cc0N bs c0) c1 W))[tj]? with
    | none => rw [hVt] at hv; simp at hv
    | some v =>
      obtain ⟨a, b', c, d⟩ := v
      rw [hVt] at hv
      simp only [Bool.and_eq_true, Nat.ble_eq, Nat.mul_eq] at hv
      obtain ⟨⟨⟨⟨hb1, hc1⟩, hd1⟩, hkey⟩, hch⟩ := hv
      have hS := SC_posQ
      have hal0 : (0 : ℚ) < tq (cc0N bs c0) := tq_pos hal1
      have hbe0 : 0 < c1 := by omega
      -- the tail window
      obtain ⟨e1, he1, w1, hw1, hadm1', hveq1⟩ := mem_vw hadm (List.mem_of_getElem? hVt)
      obtain ⟨a1, b1, c1', d1⟩ := w1
      obtain ⟨ha1, hb1', hc1'', hd1'⟩ := winOKN_pos (hWv _ (List.mem_of_getElem? hw1))
      have hua := uPair_props (alN := cc0N bs c0) (n := e1.2) ha1 hb1' hal1
      simp only [vwinN, Prod.mk.injEq] at hveq1
      obtain ⟨hea, -, -, -⟩ := hveq1
      have ha0 : 0 < a := by rw [hea]; exact hua.1
      have haq : (0 : ℚ) < a := by exact_mod_cast ha0
      have hbq : (0 : ℚ) < b' := by exact_mod_cast hb1
      have hcq : (0 : ℚ) < c := by exact_mod_cast hc1
      have hdq : (0 : ℚ) < d := by exact_mod_cast hd1
      have hkeyq : ((10 + 9 * tN : ℕ) : ℚ) * a * d ≤ ((8 + 9 * tN : ℕ) : ℚ) * c * b' := by exact_mod_cast hkey
      push_cast at hkeyq
      have hle : (a : ℚ) / b' ≤ (c : ℚ) / d := by
        rw [div_le_div_iff₀ hbq hdq]
        have k1 : (10 + 9 * (tN : ℚ)) * (a * d) ≤ (10 + 9 * (tN : ℚ)) * (c * b') := by
          nlinarith [mul_pos hcq hbq]
        have := le_of_mul_le_mul_left k1 (by positivity)
        linarith
      have hN : (10 : ℚ) * ((a : ℚ) / b') - 8 * ((c : ℚ) / d) ≤ 9 * tN * ((c : ℚ) / d - (a : ℚ) / b') := by
        have e : 9 * (tN : ℚ) * ((c : ℚ) / d - (a : ℚ) / b') - (10 * ((a : ℚ) / b') - 8 * ((c : ℚ) / d))
            = ((8 + 9 * tN) * c * b' - (10 + 9 * tN) * a * d) / (b' * d) := by
          field_simp; ring
        have hnn : (0 : ℚ) ≤ ((8 + 9 * tN) * c * b' - (10 + 9 * tN) * a * d) / (b' * d) := by
          apply div_nonneg _ (by positivity)
          linarith
        linarith
      have hch' := chainN_imp (vp.filterMap (vwOf (cc0N bs c0) c1 W)) 0 ((9 * tN + 1) * d) (9 * c)
        (by omega) ch (cc0N bs c0) SC SC_pos hch
      rw [show ((0 : ℕ) : ℚ) / 9 = 0 by simp] at hch'
      have hhi : (((9 * tN + 1 : ℚ)) / (9 * ((c : ℚ) / d))) = (((9 * tN + 1) * d : ℕ) : ℚ) / ((9 * c : ℕ) : ℚ) := by
        push_cast; field_simp
      -- the semantics
      intro z hz hpos hB hbz
      have hlen : (bs.map bq).length = 5 := by simp [h5']
      have hbz' : (tq c0 : ℝ) ≤ z 5 ∧ z 5 ≤ (tq c1 : ℝ) := by
        have := hbz
        rw [hlen] at this
        exact this
      have hlast := lastLo0_le hz hpos hB
      rw [hlen] at hlast
      have hlo : ((tq (cc0N bs c0) : ℚ) : ℝ) ≤ z 5 := by
        rw [← cc0_map]; simp only [cc0]; push_cast; exact max_le hbz'.1 hlast
      have hylo : ((tq (cc0N bs c0) : ℚ) : ℝ) ≤ z 6 := le_trans hlo (hz (by norm_num))
      have hcov : CovR ((vp.filterMap (vwOf (cc0N bs c0) c1 W)).map wq) 0 (z 6) := by
        rcases le_total (z 6) ((((((9 * tN + 1) * d : ℕ) : ℚ) / ((9 * c : ℕ) : ℚ) : ℚ)) : ℝ) with hx | hx
        · exact chainOK_sound _ 0 _ (tq (cc0N bs c0)) ch _ hch'
            (fun x h1 h2 => absurd h2 (not_lt.2 h1)) _ hylo hx
        · refine tail_cov _ (wq (a, b', c, d)) ?_ (by simp only [wq]; positivity)
            (by simp only [wq]; exact hle) tN (by simp only [wq]; exact hN) _ ?_
          · refine List.mem_of_getElem? (i := tj) ?_
            simp [List.getElem?_map, hVt]
          · simp only [wq]
            rw [hhi]; exact hx
      obtain ⟨wq0, hwm, mm, hm0, hprop, hl, hr⟩ := hcov
      obtain ⟨v, hvV, rfl⟩ := List.mem_map.1 hwm
      obtain ⟨ua, ub, wa, wb⟩ := v
      obtain ⟨e, he, w0, hw0, hadm0, hveq⟩ := mem_vw hadm hvV
      obtain ⟨a0, b0, c0', d0⟩ := w0
      have hwin := hWv _ (List.mem_of_getElem? hw0)
      obtain ⟨ha0, hb0, hc0, hd0⟩ := winOKN_pos hwin
      have hwq := winOKN_imp hwin
      have hu := uPair_props (alN := cc0N bs c0) (n := e.2) ha0 hb0 hal1
      have hw := wPair_props (beN := c1) (n := e.2) hc0 hd0 hbe0
      simp only [vwinN, Prod.mk.injEq] at hveq
      obtain ⟨hea, heb, hec, hed⟩ := hveq
      simp only [admN, Bool.and_eq_true, Nat.ble_eq, Nat.mul_eq] at hadm0
      obtain ⟨hadA, hadB⟩ := hadm0
      obtain ⟨hp1, hpq1⟩ := winOK_basic hwq
      have hu' : 0 < ua ∧ 0 < ub ∧ (a0 : ℚ) / b0 ≤ (ua : ℚ) / ub ∧
          (e.2 : ℚ) + 1 / 9 ≤ ((ua : ℚ) / ub) * tq (cc0N bs c0) := by
        rw [hea, heb]; exact hu
      have hw' : 0 < wa ∧ 0 < wb ∧ (wa : ℚ) / wb ≤ (c0' : ℚ) / d0 ∧
          ((wa : ℚ) / wb) * tq c1 ≤ (e.2 : ℚ) + 8 / 9 := by
        rw [hec, hed]; exact hw
      clear hu hw hea heb hec hed
      obtain ⟨hua1, hub1, hu3, hu4⟩ := hu'
      obtain ⟨hwa1, hwb1, hw3, hw4⟩ := hw'
      have hb0q : (0 : ℚ) < b0 := by exact_mod_cast hb0
      have hd0q : (0 : ℚ) < d0 := by exact_mod_cast hd0
      have ha0q : (0 : ℚ) < a0 := by exact_mod_cast ha0
      have hubq : (0 : ℚ) < ub := by exact_mod_cast hub1
      have hwbq : (0 : ℚ) < wb := by exact_mod_cast hwb1
      have huaq : (0 : ℚ) < ua := by exact_mod_cast hua1
      have hwaq : (0 : ℚ) < wa := by exact_mod_cast hwa1
      have hUq : (0 : ℚ) < (ua : ℚ) / ub := by positivity
      have hWq : (0 : ℚ) < (wa : ℚ) / wb := by positivity
      have hadm1 : ((a0 : ℚ) / b0) * tq c1 ≤ (e.2 : ℚ) + 8 / 9 := by
        unfold tq
        rw [div_mul_div_comm, div_le_iff₀ (by positivity)]
        have : ((9 * a0 * c1 : ℕ) : ℚ) ≤ (((9 * e.2 + 8) * b0 * SC : ℕ) : ℚ) := by exact_mod_cast hadA
        push_cast at this
        linarith
      have hadm2 : (e.2 : ℚ) + 1 / 9 ≤ ((c0' : ℚ) / d0) * tq (cc0N bs c0) := by
        unfold tq
        rw [div_mul_div_comm, le_div_iff₀ (by positivity)]
        have : (((9 * e.2 + 1) * d0 * SC : ℕ) : ℚ) ≤ ((9 * c0' * cc0N bs c0 : ℕ) : ℚ) := by exact_mod_cast hadB
        push_cast at this
        linarith
      -- the lap of y
      simp only [ivl, wq] at hl hr
      push_cast at hl hr
      have hWr : (0 : ℝ) < (wa : ℝ) / wb := div_pos (by exact_mod_cast hwa1) (by exact_mod_cast hwb1)
      have hUr : (0 : ℝ) < (ua : ℝ) / ub := div_pos (by exact_mod_cast hua1) (by exact_mod_cast hub1)
      have hy1 : (mm : ℝ) + 1 / 9 ≤ z 6 * ((wa : ℝ) / wb) := by
        have h1 := le_trans (le_max_left _ _) hl
        rw [div_le_iff₀ hWr] at h1
        linarith
      have hy2 : z 6 * ((ua : ℝ) / ub) ≤ (mm : ℝ) + 8 / 9 := by
        rw [le_div_iff₀ hUr] at hr
        linarith
      have q1 := qle hu3
      have q2 := qle hu4
      have q3 := qle hw3
      have q4 := qle hw4
      have q5 := qle hadm1
      have q6 := qle hadm2
      have q7 := qle hpq1
      have q8 : (0 : ℝ) < (a0 : ℝ) / b0 := div_pos (by exact_mod_cast ha0) (by exact_mod_cast hb0)
      push_cast at q1 q2 q3 q4 q5 q6 q7
      obtain ⟨t, ht1, ht2, g5, g6⟩ := vmain (x := z 5) (y := z 6) (al := ((tq (cc0N bs c0) : ℚ) : ℝ))
        (be := ((tq c1 : ℚ) : ℝ)) (p := (a0 : ℝ) / b0) (q := (c0' : ℝ) / d0)
        (U := (ua : ℝ) / ub) (W := (wa : ℝ) / wb) (n := e.2) (m := mm)
        (by exact_mod_cast hal0) hlo hbz'.2 (hz (by norm_num)) q8 q7 hWr q1 q2 q3 q4 q5 q6 hy1 hy2
      have hwin' := winOK_sound hwq hz hpos hB t (by push_cast; exact ht1) (by push_cast; exact ht2)
      obtain ⟨hR, hall⟩ := hwin'
      refine ⟨t, hR, fun j hj => ?_⟩
      rcases lt_trichotomy j 5 with hj5 | rfl | hj5
      · exact hall j (by rw [hlen]; exact hj5)
      · exact g5
      · have : j = 6 := by omega
        subst this
        exact g6

/-! ## the lane reader and the leaf (payload: a slice of the chunk pool, 32-bit lanes) -/

/-- lanes: `k`, windows (4 each), `nv`, pairs `(window, lap)` (2 each), `tj`, `tN`, `cm`, chain pairs `(index, lap)`.
The reader is untrusted: `vRead_sound` holds for every `T`. -/
def vRead (bs : List (ℕ × ℕ)) (b : NBase) (T : ℕ) : Bool :=
  vCheckL bs b (winsFrom T 0 (ln T 0)) (pairsFrom T (4 * ln T 0 + 2) 0 (ln T (4 * ln T 0 + 1)))
    (ln T (4 * ln T 0 + 2 * ln T (4 * ln T 0 + 1) + 2)) (ln T (4 * ln T 0 + 2 * ln T (4 * ln T 0 + 1) + 3))
    (pairsFrom T (4 * ln T 0 + 2 * ln T (4 * ln T 0 + 1) + 5) 0 (ln T (4 * ln T 0 + 2 * ln T (4 * ln T 0 + 1) + 4)))

theorem vRead_sound (bs : List (ℕ × ℕ)) (b : NBase) (T : ℕ) (h : vRead bs b T = true) :
    NodeSem (bs.map bq) (toBase b) :=
  vCheckL_sound _ _ _ _ _ _ _ h

def vI (P : ℕ) : NSt → ℕ → Bool
  | .node bs b, pl => vRead bs b (poolGet P pl)
  | _, _ => false

def vLeafV (P : ℕ) : Leaf nFrame where
  check := vI P
  sound := by
    intro s pl h
    cases s with
    | node bs b => exact vRead_sound bs b _ h
    | gch _ _ _ _ => simp [vI] at h

end Delta5.K6.Fast3

#print axioms Delta5.K6.Fast3.vmain
#print axioms Delta5.K6.Fast3.vCheckL_sound
#print axioms Delta5.K6.Fast3.vLeafV
