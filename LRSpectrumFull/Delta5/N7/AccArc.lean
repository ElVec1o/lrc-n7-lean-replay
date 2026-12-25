import LRSpectrumFull.CoveringAtInfinity

/-!
# N7.AccArc: task group B (cover primitive), FABLE_N7 PROOFS section 2

Lemma ARC (non-strict and strict), Lemma TAIL, robust form (Lemma G), and the list walk of a cover leaf with
its soundness (Theorem COVER, abstracted: the fragments and the free-top constant are hypotheses).
Mathlib real arithmetic only.  No sorry, no axiom, no native_decide.  Written 2026-12-26 (Sonnet 5.5).
-/

open CoveringAtInfinity

namespace Delta5.N7acc

lemma nd_win (c : ℤ) (x : ℝ) (h1 : (c : ℝ) + 1 / 9 ≤ x) (h2 : x ≤ (c : ℝ) + 8 / 9) : 1 / 9 ≤ nd x := by
  unfold nd
  rcases le_or_gt (round x) c with h | h
  · have : ((round x : ℤ) : ℝ) ≤ c := by exact_mod_cast h
    rw [abs_of_nonneg (by linarith)]; linarith
  · have h' : (c : ℝ) + 1 ≤ ((round x : ℤ) : ℝ) := by exact_mod_cast h
    rw [abs_of_nonpos (by linarith)]; linarith

/-- Lemma ARC (fragment lemma). -/
theorem arc_fragment (y u w U W c : ℝ) (n : ℤ) (hy : 0 < y) (hc0 : 0 ≤ c) (hc : c ≤ 7 / 9)
    (huw : u ≤ w) (hU : u ≤ U) (hW : W ≤ w)
    (h1 : (n : ℝ) + 1 / 9 + c ≤ y * W) (h2 : y * U ≤ (n : ℝ) + 8 / 9 - c)
    (h3 : c = 0 ∨ c ≤ y * (W - U)) :
    ∃ s e, u ≤ s ∧ s ≤ e ∧ e ≤ w ∧ c ≤ y * (e - s) ∧
      ∀ τ, s ≤ τ → τ ≤ e → (n : ℝ) + 1 / 9 ≤ y * τ ∧ y * τ ≤ (n : ℝ) + 8 / 9 := by
  set s := max u (((n : ℝ) + 1 / 9) / y) with hs
  set e := min w (((n : ℝ) + 8 / 9) / y) with he
  have hys : y * s = max (y * u) ((n : ℝ) + 1 / 9) := by
    rw [hs, mul_max_of_nonneg _ _ hy.le]; congr 1; field_simp
  have hye : y * e = min (y * w) ((n : ℝ) + 8 / 9) := by
    rw [he, mul_min_of_nonneg _ _ hy.le]; congr 1; field_simp
  have yu : y * u ≤ y * U := mul_le_mul_of_nonneg_left hU hy.le
  have yW : y * W ≤ y * w := mul_le_mul_of_nonneg_left hW hy.le
  have yuw : y * u ≤ y * w := mul_le_mul_of_nonneg_left huw hy.le
  have hsl : y * u ≤ y * s := by rw [hys]; exact le_max_left _ _
  have hsl2 : (n : ℝ) + 1 / 9 ≤ y * s := by rw [hys]; exact le_max_right _ _
  have hel : y * e ≤ y * w := by rw [hye]; exact min_le_left _ _
  have hel2 : y * e ≤ (n : ℝ) + 8 / 9 := by rw [hye]; exact min_le_right _ _
  have hlen : c ≤ y * (e - s) := by
    have hch : (y * s = y * u ∨ y * s = (n : ℝ) + 1 / 9) := by
      rw [hys]; rcases le_total (y * u) ((n : ℝ) + 1 / 9) with h | h
      · right; exact max_eq_right h
      · left; exact max_eq_left h
    have hce : (y * e = y * w ∨ y * e = (n : ℝ) + 8 / 9) := by
      rw [hye]; rcases le_total (y * w) ((n : ℝ) + 8 / 9) with h | h
      · left; exact min_eq_left h
      · right; exact min_eq_right h
    rw [mul_sub]
    have hc3 : c ≤ y * w - y * u := by
      rcases h3 with h | h
      · subst h; linarith
      · rw [mul_sub] at h; linarith
    rcases hch with a | a <;> rcases hce with b | b <;> linarith
  have hse : s ≤ e := by
    have : y * s ≤ y * e := by linarith
    exact le_of_mul_le_mul_left this hy
  refine ⟨s, e, le_max_left _ _, hse, min_le_left _ _, hlen, ?_⟩
  intro τ ht1 ht2
  constructor
  · nlinarith
  · nlinarith

/-- Lemma ARC, strict form (a strict constant `0 < c < 7/9`, e.g. `4/9` for two remaining runners). -/
theorem arc_fragment_strict (y u w U W c : ℝ) (n : ℤ) (hy : 0 < y) (hc0 : 0 < c) (hc : c < 7 / 9)
    (huw : u ≤ w) (hU : u ≤ U) (hW : W ≤ w)
    (h1 : (n : ℝ) + 1 / 9 + c < y * W) (h2 : y * U < (n : ℝ) + 8 / 9 - c)
    (h3 : c < y * (W - U)) :
    ∃ s e, u ≤ s ∧ s ≤ e ∧ e ≤ w ∧ c < y * (e - s) ∧
      ∀ τ, s ≤ τ → τ ≤ e → (n : ℝ) + 1 / 9 ≤ y * τ ∧ y * τ ≤ (n : ℝ) + 8 / 9 := by
  set s := max u (((n : ℝ) + 1 / 9) / y) with hs
  set e := min w (((n : ℝ) + 8 / 9) / y) with he
  have hys : y * s = max (y * u) ((n : ℝ) + 1 / 9) := by
    rw [hs, mul_max_of_nonneg _ _ hy.le]; congr 1; field_simp
  have hye : y * e = min (y * w) ((n : ℝ) + 8 / 9) := by
    rw [he, mul_min_of_nonneg _ _ hy.le]; congr 1; field_simp
  have yu : y * u ≤ y * U := mul_le_mul_of_nonneg_left hU hy.le
  have yW : y * W ≤ y * w := mul_le_mul_of_nonneg_left hW hy.le
  have hsl : y * u ≤ y * s := by rw [hys]; exact le_max_left _ _
  have hsl2 : (n : ℝ) + 1 / 9 ≤ y * s := by rw [hys]; exact le_max_right _ _
  have hel : y * e ≤ y * w := by rw [hye]; exact min_le_left _ _
  have hel2 : y * e ≤ (n : ℝ) + 8 / 9 := by rw [hye]; exact min_le_right _ _
  have hlen : c < y * (e - s) := by
    have hch : (y * s = y * u ∨ y * s = (n : ℝ) + 1 / 9) := by
      rw [hys]; rcases le_total (y * u) ((n : ℝ) + 1 / 9) with h | h
      · right; exact max_eq_right h
      · left; exact max_eq_left h
    have hce : (y * e = y * w ∨ y * e = (n : ℝ) + 8 / 9) := by
      rw [hye]; rcases le_total (y * w) ((n : ℝ) + 8 / 9) with h | h
      · left; exact min_eq_left h
      · right; exact min_eq_right h
    rw [mul_sub]
    rw [mul_sub] at h3
    rcases hch with a | a <;> rcases hce with b | b <;> linarith
  have hse : s ≤ e := by
    have : y * s ≤ y * e := by nlinarith
    exact le_of_mul_le_mul_left this hy
  refine ⟨s, e, le_max_left _ _, hse, min_le_left _ _, hlen, ?_⟩
  intro τ ht1 ht2
  constructor
  · nlinarith
  · nlinarith

/-- Lemma TAIL. -/
theorem tail_good (y u w U W : ℝ) (hy : 0 < y) (hU : u ≤ U) (hW : W ≤ w) (hUW : U < W)
    (h : 2 / 9 ≤ y * (W - U)) : ∃ τ, u ≤ τ ∧ τ ≤ w ∧ 1 / 9 ≤ nd (y * τ) := by
  by_cases hn : 1 / 9 ≤ nd (y * U)
  · exact ⟨U, hU, by linarith, hn⟩
  · push_neg at hn
    set k : ℤ := round (y * U) with hk
    have hnd : |y * U - k| < 1 / 9 := hn
    rw [abs_lt] at hnd
    have hτ : y * (((k : ℝ) + 1 / 9) / y) = (k : ℝ) + 1 / 9 := by field_simp
    have hl : U ≤ ((k : ℝ) + 1 / 9) / y := by
      rw [le_div_iff₀ hy]; linarith
    have hr : ((k : ℝ) + 1 / 9) / y ≤ W := by
      rw [div_le_iff₀ hy]; rw [mul_sub] at h; linarith
    refine ⟨((k : ℝ) + 1 / 9) / y, by linarith, by linarith, ?_⟩
    rw [hτ]
    exact nd_win k _ le_rfl (by linarith)

/-- robust form (Lemma G): a speed box is in one good arc on a whole time window. -/
theorem robust_arc (lo hi p q : ℝ) (n : ℤ) (h0 : 0 ≤ p) (hlo : 0 < lo)
    (h1 : (n : ℝ) + 1 / 9 ≤ lo * p) (h2 : hi * q ≤ (n : ℝ) + 8 / 9) :
    ∀ z τ, lo ≤ z → z ≤ hi → p ≤ τ → τ ≤ q → 1 / 9 ≤ nd (z * τ) := by
  intro z τ hz1 hz2 ht1 ht2
  have hz0 : 0 ≤ z := by linarith
  have ht0 : 0 ≤ τ := by linarith
  apply nd_win n
  · nlinarith
  · nlinarith

/-! ## the list walk of a cover leaf (rational data) -/

/-- one piece: right breakpoint, window index, lap -/
structure Piece where
  b : ℚ
  k : ℕ
  n : ℤ

/-- ARC conditions (i)-(iii) and `c ≤ 7/9` for the piece at left end `α`; windows are `(U, W)` pairs. -/
def pieceOK (c : ℚ) (wins : List (ℚ × ℚ)) (α : ℚ) (p : Piece) : Bool :=
  match wins[p.k]? with
  | none => false
  | some (U, W) =>
    decide (0 < α) && decide (0 ≤ c) && decide (c ≤ 7 / 9) && decide (0 ≤ p.n) &&
    decide ((p.n : ℚ) + 1 / 9 + c ≤ α * W) && decide (p.b * U ≤ (p.n : ℚ) + 8 / 9 - c) &&
    (decide (c = 0) || decide (c ≤ α * (W - U)))

/-- walk the pieces; returns the final breakpoint. Each piece must start where the previous ended. -/
def coverEnd (c : ℚ) (wins : List (ℚ × ℚ)) : ℚ → List Piece → Option ℚ
  | α, [] => some α
  | α, p :: ps => if pieceOK c wins α p && decide (α ≤ p.b) then coverEnd c wins p.b ps else none

/-- every `y ≥ α` is in a checked piece, beyond the final breakpoint, or is the start of an empty walk -/
theorem coverEnd_sound (c : ℚ) (wins : List (ℚ × ℚ)) :
    ∀ (ps : List Piece) (α β : ℚ), coverEnd c wins α ps = some β → ∀ y : ℚ, α ≤ y →
      (∃ p ∈ ps, ∃ a : ℚ, pieceOK c wins a p = true ∧ a ≤ y ∧ y ≤ p.b) ∨ β < y ∨ (ps = [] ∧ y = α) := by
  intro ps
  induction ps with
  | nil =>
    intro α β h y hy
    simp only [coverEnd, Option.some.injEq] at h
    subst h
    rcases eq_or_lt_of_le hy with e | e
    · right; right; exact ⟨rfl, e.symm⟩
    · right; left; exact e
  | cons p ps ih =>
    intro α β h y hy
    simp only [coverEnd] at h
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      rcases le_or_gt y p.b with hyb | hyb
      · left; exact ⟨p, List.mem_cons_self .., α, hc.1, hy, hyb⟩
      · rcases ih p.b β h y hyb.le with ⟨q, hq, a, ha⟩ | hb | ⟨_, e⟩
        · left; exact ⟨q, List.mem_cons_of_mem _ hq, a, ha⟩
        · right; left; exact hb
        · exfalso; linarith
    · exact absurd h (by simp)

/-- **Theorem COVER (semantic core).** One tracked point, windows given by fragments `[u k, w k]` with
`u k ≤ U k`, `W k ≤ w k`.  A checked piece containing the base speed `y` yields a sub-fragment of `[u k, w k]` on which `y`
is in a good arc and which has length `≥ c / y`; the free-top hypothesis `hF` (the remaining runners cannot cover such an
interval) then finishes.  `Rest τ` is the property of the remaining runners. -/
theorem cover_piece_sound (c : ℚ) (wins : List (ℚ × ℚ)) (p : Piece) (a : ℚ) (hp : pieceOK c wins a p = true)
    (y : ℝ) (hay : (a : ℝ) ≤ y) (hyb : y ≤ (p.b : ℝ)) (u w : ℕ → ℝ)
    (hu : ∀ k (U W : ℚ), wins[k]? = some (U, W) → u k ≤ U ∧ (W : ℝ) ≤ w k ∧ u k ≤ w k)
    (Rest : ℝ → Prop)
    (hF : ∀ s e : ℝ, s ≤ e → ((c : ℝ) ≤ y * (e - s)) → ∃ τ, s ≤ τ ∧ τ ≤ e ∧ Rest τ) :
    ∃ τ, u p.k ≤ τ ∧ τ ≤ w p.k ∧ 1 / 9 ≤ nd (y * τ) ∧ Rest τ := by
  unfold pieceOK at hp
  cases hw : wins[p.k]? with
  | none => rw [hw] at hp; exact absurd hp (by simp)
  | some UW =>
    obtain ⟨U, W⟩ := UW
    rw [hw] at hp
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hp
    obtain ⟨⟨⟨⟨⟨⟨ha0, hc0⟩, hc7⟩, hn0⟩, h1⟩, h2⟩, h3⟩ := hp
    obtain ⟨huU, hWw, huw⟩ := hu p.k U W hw
    have ha0' : (0 : ℝ) < a := by exact_mod_cast ha0
    have hy0 : 0 < y := lt_of_lt_of_le ha0' hay
    have hc0' : (0 : ℝ) ≤ c := by have := (Rat.cast_le (K := ℝ)).2 hc0; simpa using this
    have hc7' : (c : ℝ) ≤ 7 / 9 := by have := (Rat.cast_le (K := ℝ)).2 hc7; push_cast at this; linarith
    have hn0' : (0 : ℝ) ≤ p.n := by exact_mod_cast hn0
    have h1' : (p.n : ℝ) + 1 / 9 + c ≤ a * W := by
      have := (Rat.cast_le (K := ℝ)).2 h1; push_cast at this; linarith
    have h2' : (p.b : ℝ) * U ≤ (p.n : ℝ) + 8 / 9 - c := by
      have := (Rat.cast_le (K := ℝ)).2 h2; push_cast at this; linarith
    have hU0 : (U : ℝ) ≤ 0 ∨ (0 : ℝ) < U := le_or_gt _ _
    -- reduce the y-conditions to the endpoint conditions
    have hW0 : (0 : ℝ) ≤ W := by
      by_contra hneg
      push_neg at hneg
      have : (a : ℝ) * W ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ha0'.le hneg.le
      linarith
    have h1y : (p.n : ℝ) + 1 / 9 + c ≤ y * W := le_trans h1' (mul_le_mul_of_nonneg_right hay hW0)
    have h2y : y * U ≤ (p.n : ℝ) + 8 / 9 - c := by
      rcases hU0 with hn | hpz
      · have : y * U ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hy0.le hn
        have hb0 : (0 : ℝ) ≤ (p.n : ℝ) + 8 / 9 - c := by linarith
        linarith
      · exact le_trans (mul_le_mul_of_nonneg_right hyb hpz.le) h2'
    have h3y : (c : ℝ) = 0 ∨ (c : ℝ) ≤ y * (W - U) := by
      rcases h3 with h | h
      · left; exact_mod_cast h
      · right
        have h' : (c : ℝ) ≤ a * (W - U) := by
          have := (Rat.cast_le (K := ℝ)).2 h; push_cast at this; linarith
        by_cases hWU : (U : ℝ) ≤ W
        · exact le_trans h' (mul_le_mul_of_nonneg_right hay (by linarith))
        · -- W < U: then a(W-U) < 0 ≤ c contradiction unless c ≤ negative; c ≥ 0 forces nothing, handle directly
          exfalso
          have : a * ((W : ℝ) - U) < 0 := mul_neg_of_pos_of_neg ha0' (by linarith)
          linarith
    obtain ⟨s, e, hs1, hse, he1, hlen, hgood⟩ :=
      arc_fragment y (u p.k) (w p.k) U W c p.n hy0 hc0' hc7' huw huU hWw h1y h2y h3y
    obtain ⟨τ, ht1, ht2, hr⟩ := hF s e hse hlen
    exact ⟨τ, by linarith, by linarith, nd_win p.n _ (hgood τ ht1 ht2).1 (hgood τ ht1 ht2).2, hr⟩

end Delta5.N7acc

#print axioms Delta5.N7acc.arc_fragment
#print axioms Delta5.N7acc.arc_fragment_strict
#print axioms Delta5.N7acc.tail_good
#print axioms Delta5.N7acc.robust_arc
#print axioms Delta5.N7acc.coverEnd_sound
#print axioms Delta5.N7acc.cover_piece_sound
