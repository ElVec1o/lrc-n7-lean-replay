import LRSpectrumFull.Delta5.K6.Fast.NA

/-!
# Delta5.K6.Fast.NB: natural-number window and chain tests that imply the rational ones (LEAN_K6TOK, 2026-12-26)

* `winOKN bs a b c d` tests Lemma G for the window `[a/b, c/d]` against boxes `x / SC` using only `ℕ`
  arithmetic (one natural division for the floor, cross multiplication for all comparisons);
  `winOKN_imp`: it implies `winOK (bs.map bq) (a/b) (c/d)`.
* `chainN` is `chainOK` with every interval end kept as a pair of naturals (numerator, denominator);
  `chainN_imp`: it implies `chainOK` on the rational data.  `kk / 9` is the free-top constant `cp`.
-/

open CoveringAtInfinity Delta5.Plan.All Delta5.K6

namespace Delta5.K6.Fast

/-- the window `(a/b, c/d)` -/
def wq (w : ℕ × ℕ × ℕ × ℕ) : ℚ × ℚ := ((w.1 : ℚ) / (w.2.1 : ℚ), (w.2.2.1 : ℚ) / (w.2.2.2 : ℚ))

def boxOKN (a b c d x y : ℕ) : Bool :=
  decide (b * SC ≤ 9 * a * x) &&
    decide (9 * c * y ≤ (9 * ((9 * a * x - b * SC) / (9 * b * SC)) + 8) * (d * SC))

theorem boxOKN_imp {a b c d x y : ℕ} (hb : 0 < b) (hd : 0 < d) (h : boxOKN a b c d x y = true) :
    boxOK ((a : ℚ) / b) ((c : ℚ) / d) (tq x, tq y) = true := by
  simp only [boxOKN, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, h2⟩ := h
  have hbq : (0 : ℚ) < b := by exact_mod_cast hb
  have hdq : (0 : ℚ) < d := by exact_mod_cast hd
  have hS := SC_posQ
  have hD : (0 : ℚ) < ((9 * b * SC : ℕ) : ℚ) := by
    have : 0 < 9 * b * SC := by have := SC_pos; positivity
    exact_mod_cast this
  have hr : (a : ℚ) / b * tq x - 1 / 9 = ((9 * a * x - b * SC : ℕ) : ℚ) / ((9 * b * SC : ℕ) : ℚ) := by
    rw [Nat.cast_sub h1]
    unfold tq
    push_cast
    field_simp
  have hfl : ⌊(a : ℚ) / b * tq x - 1 / 9⌋ = (((9 * a * x - b * SC) / (9 * b * SC) : ℕ) : ℤ) := by
    rw [hr, Rat.floor_natCast_div_natCast]
    norm_cast
  have h2q : (9 : ℚ) * c * y ≤ (9 * (((9 * a * x - b * SC) / (9 * b * SC) : ℕ) : ℚ) + 8) * (d * SC) := by
    exact_mod_cast h2
  simp only [boxOK, hfl, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨Int.natCast_nonneg _, ?_⟩
  rw [Int.cast_natCast]
  unfold tq
  rw [div_mul_div_comm, div_le_iff₀ (by positivity)]
  linarith

def winOKN (bs : List (ℕ × ℕ)) (a b c d : ℕ) : Bool :=
  decide (0 < b) && decide (0 < d) && decide (b ≤ 9 * a) && decide (a * d ≤ c * b) &&
    (decide (9 * c ≤ 8 * d) || (decide (10 * b ≤ 9 * a) && decide (9 * c ≤ 17 * d))) &&
    (clampN 0 bs).all (fun e => boxOKN a b c d e.1 e.2)

theorem winOKN_imp {bs : List (ℕ × ℕ)} {a b c d : ℕ} (h : winOKN bs a b c d = true) :
    winOK (bs.map bq) ((a : ℚ) / b) ((c : ℚ) / d) = true := by
  simp only [winOKN, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hb, hd⟩, h1⟩, h2⟩, h3⟩, h4⟩ := h
  have hbq : (0 : ℚ) < b := by exact_mod_cast hb
  have hdq : (0 : ℚ) < d := by exact_mod_cast hd
  simp only [winOK, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · rw [div_le_div_iff₀ (by norm_num) hbq]
    have : (b : ℚ) ≤ 9 * a := by exact_mod_cast h1
    linarith
  · rw [div_le_div_iff₀ hbq hdq]
    have : (a : ℚ) * d ≤ c * b := by exact_mod_cast h2
    linarith
  · rcases h3 with h3 | ⟨h3, h3'⟩
    · left
      rw [div_le_div_iff₀ hdq (by norm_num)]
      have : (9 : ℚ) * c ≤ 8 * d := by exact_mod_cast h3
      linarith
    · right
      refine ⟨?_, ?_⟩
      · rw [div_le_div_iff₀ (by norm_num) hbq]
        have : (10 : ℚ) * b ≤ 9 * a := by exact_mod_cast h3
        linarith
      · rw [div_le_div_iff₀ hdq (by norm_num)]
        have : (9 : ℚ) * c ≤ 17 * d := by exact_mod_cast h3'
        linarith
  · rw [clamp_map, List.all_eq_true]
    intro e he
    obtain ⟨f, hf, rfl⟩ := List.mem_map.1 he
    exact boxOKN_imp hb hd (List.all_eq_true.1 h4 f hf)

/-! ## chains -/

def chainN (W : List (ℕ × ℕ × ℕ × ℕ)) (kk hiN hiD : ℕ) : ℕ → ℕ → List (ℕ × ℕ) → Bool
  | rN, rD, [] => decide (hiN * rD < rN * hiD)
  | rN, rD, (j, n) :: rest =>
    match W[j]? with
    | none => false
    | some (a, b, c, d) =>
      decide (0 < a) && decide (0 < b) && decide (0 < c) && decide (0 < d) && decide (kk ≤ 8) &&
      (decide (kk = 0) || decide (a * d < c * b)) &&
      decide ((9 * n + 1 + kk) * d * rD ≤ rN * (9 * c)) &&
      (decide (kk = 0) || decide (kk * b * d * rD ≤ rN * (9 * (c * b - a * d)))) &&
      (decide (hiN * (9 * a) ≤ (9 * n + 8 - kk) * b * hiD) ||
        chainN W kk hiN hiD ((9 * n + 8 - kk) * b) (9 * a) rest)

theorem chainN_imp (W : List (ℕ × ℕ × ℕ × ℕ)) (kk hiN hiD : ℕ) (hhi : 0 < hiD) :
    ∀ (ch : List (ℕ × ℕ)) (rN rD : ℕ), 0 < rD → chainN W kk hiN hiD rN rD ch = true →
      chainOK (W.map wq) ((kk : ℚ) / 9) ((hiN : ℚ) / hiD) ((rN : ℚ) / rD) ch = true
  | [], rN, rD, hrD, h => by
    simp only [chainN, decide_eq_true_eq] at h
    simp only [chainOK, decide_eq_true_eq]
    rw [div_lt_div_iff₀ (by exact_mod_cast hhi) (by exact_mod_cast hrD)]
    exact_mod_cast h
  | (j, n) :: rest, rN, rD, hrD, h => by
    simp only [chainN] at h
    cases hw : W[j]? with
    | none => rw [hw] at h; simp at h
    | some w =>
      obtain ⟨a, b, c, d⟩ := w
      rw [hw] at h
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨ha, hb⟩, hc⟩, hd⟩, hk8⟩, hkc⟩, hA1⟩, hA2⟩, hend⟩ := h
      have haq : (0 : ℚ) < a := by exact_mod_cast ha
      have hbq : (0 : ℚ) < b := by exact_mod_cast hb
      have hcq : (0 : ℚ) < c := by exact_mod_cast hc
      have hdq : (0 : ℚ) < d := by exact_mod_cast hd
      have hrDq : (0 : ℚ) < rD := by exact_mod_cast hrD
      have hhiq : (0 : ℚ) < hiD := by exact_mod_cast hhi
      have hw' : (W.map wq)[j]? = some (wq (a, b, c, d)) := by simp [List.getElem?_map, hw]
      -- the three endpoints
      have e1 : (((n : ℤ) : ℚ) + 1 / 9 + (kk : ℚ) / 9) / ((c : ℚ) / d)
          = (((9 * n + 1 + kk) * d : ℕ) : ℚ) / ((9 * c : ℕ) : ℚ) := by
        push_cast; field_simp
      have hkn : kk ≤ 9 * n + 8 := by omega
      have e3 : (((n : ℤ) : ℚ) + 8 / 9 - (kk : ℚ) / 9) / ((a : ℚ) / b)
          = (((9 * n + 8 - kk) * b : ℕ) : ℚ) / ((9 * a : ℕ) : ℚ) := by
        rw [Nat.cast_mul, Nat.cast_sub hkn]; push_cast; field_simp
      have hA2q : ((kk : ℚ) / 9) / ((c : ℚ) / d - (a : ℚ) / b) ≤ (rN : ℚ) / rD := by
        by_cases hk0 : kk = 0
        · have : (kk : ℚ) = 0 := by exact_mod_cast hk0
          rw [this, zero_div, zero_div]; positivity
        · have hlt : a * d < c * b := hkc.resolve_left hk0
          have h0 := hA2.resolve_left hk0
          have hltq : (a : ℚ) * d < c * b := by exact_mod_cast hlt
          have hne : (c : ℚ) / d - (a : ℚ) / b = (((c * b - a * d : ℕ)) : ℚ) / ((b * d : ℕ) : ℚ) := by
            rw [Nat.cast_sub hlt.le]; push_cast; field_simp
          have hpos : (0 : ℚ) < ((c * b - a * d : ℕ) : ℚ) := by
            rw [Nat.cast_sub hlt.le]; push_cast; linarith
          rw [hne, div_div_eq_mul_div, div_le_div_iff₀ hpos hrDq]
          have : (kk : ℚ) * b * d * rD ≤ rN * (9 * ((c * b - a * d : ℕ) : ℚ)) := by exact_mod_cast h0
          push_cast at this ⊢
          linarith
      have hA1q : (((n : ℤ) : ℚ) + 1 / 9 + (kk : ℚ) / 9) / ((c : ℚ) / d) ≤ (rN : ℚ) / rD := by
        rw [e1, div_le_div_iff₀ (by positivity) hrDq]
        exact_mod_cast hA1
      have hhd : ((hiN : ℚ) / hiD ≤ (((9 * n + 8 - kk) * b : ℕ) : ℚ) / ((9 * a : ℕ) : ℚ)) ∨
          chainOK (W.map wq) ((kk : ℚ) / 9) ((hiN : ℚ) / hiD) ((((9 * n + 8 - kk) * b : ℕ) : ℚ) / ((9 * a : ℕ) : ℚ)) rest
            = true := by
        rcases hend with h0 | h0
        · left
          rw [div_le_div_iff₀ hhiq (by positivity)]
          exact_mod_cast h0
        · right
          exact chainN_imp W kk hiN hiD hhi rest _ _ (by omega) h0
      simp only [chainOK, hw', wq, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, ivl]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · rcases hkc with h' | h'
        · left; have : (kk : ℚ) = 0 := by exact_mod_cast h'
          rw [this]; simp
        · right
          rw [div_lt_div_iff₀ hbq hdq]
          exact_mod_cast h'
      · exact max_le hA1q hA2q
      · rw [e3]; exact hhd

end Delta5.K6.Fast
