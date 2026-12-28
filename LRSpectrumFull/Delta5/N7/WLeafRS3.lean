import Mathlib
import LRSpectrumFull.Delta5.N7.WLeafRS2

/-!
# N7.WLeafRS3: mathematics behind the lemma leaf, a cheaper pair-row lemma, and the NAMED HYPOTHESIS for the unverified reader
(K7_AB_LEAN, 2026-12-27)

WRITTEN, NOT COMPILED.

Part A (`dom_leaf`, `cell_mono`): the two mathematical lemmas of FABLE_K7B (PROOFS sec. 1 and 3).  They are NOT used by the soundness
proof of the checker (`WLeafRS2`): the checker only needs `facet = r1 + r2 + r3` with every `r_j >= 0` on the cell.  They explain why
a converter can always find such rows (dominance chain `L_a <= L_alpha(a) <= U_beta(b) <= U_b`).

Part B (`pairR_eq_pack`): the packed pair row `up + 2 beta ones - low - jf` of `WLeafQ3B` equals `packQ (pr nv a b c)` WITHOUT any lane
check of the packed number, as soon as the integer rows `a, b, c` and `pr nv a b c` fit.  Proof by linearity in `Z` (the bias cancels
exactly) and no truncation of `Nat.sub` because the value is `packQ` of a fitting row.  A reader that proves the (cheap, per row) smallness
`4 |coefficient| < beta` of lows/ups/jf once per witness can drop the four per-pair checks of `pairOK`.

Part C (NAMED HYPOTHESIS, not proved): conditional soundness of the unverified measurement reader `readWitR`.
-/

namespace Delta5.N7acc.Q
open Delta5.N7acc

/-! ### Part A -/

/-- Lemma DOM (FABLE_K7B PROOFS sec. 1): dominance leaf -/
theorem dom_leaf {ι X : Type*} (L U : ι → X → ℝ) (C : Set X) (α β : ι → ι)
    (hα : ∀ a, ∀ x ∈ C, L a x ≤ L (α a) x) (hβ : ∀ b, ∀ x ∈ C, U (β b) x ≤ U b x)
    (hc : ∀ a b, ∀ x ∈ C, L (α a) x ≤ U (β b) x) : ∀ a b, ∀ x ∈ C, L a x ≤ U b x :=
  fun a b x hx => (hα a x hx).trans ((hc a b x hx).trans (hβ b x hx))

/-- Lemma HOIST (i): a longer row list has a smaller cell -/
theorem cell_mono (nv : ℕ) (R S : List (List ℤ)) (x : ℕ → ℝ) : Cell nv (R ++ S) x → Cell nv R x :=
  fun h r hr => h r (List.mem_append_left S hr)

/-! ### Part B -/

/-- a pair row of three small integer rows fits -/
lemma rowFit_pr_of_small (p : Par) (nv : ℕ) (hL : p.L = nv + 1) (a b c : List ℤ)
    (ha : ∀ l < p.L, 4 * |cf a l| < (p.beta : ℤ)) (hb : ∀ l < p.L, 4 * |cf b l| < (p.beta : ℤ))
    (hc : ∀ l < p.L, 4 * |cf c l| < (p.beta : ℤ)) : RowFit p (pr nv a b c) := by
  refine ⟨?_, fun l hl => ?_⟩
  · unfold pr; rw [length_mk]; omega
  · have hl' : l < nv + 1 := by omega
    have e : cf (pr nv a b c) l = cf b l - cf a l - cf c l := by unfold pr; exact cf_mk _ _ _ hl'
    rw [e, abs_lt]
    have h1 := ha l hl
    have h2 := hb l hl
    have h3 := hc l hl
    obtain ⟨a1, a2⟩ := abs_le.1 (le_refl |cf a l|)
    obtain ⟨b1, b2⟩ := abs_le.1 (le_refl |cf b l|)
    obtain ⟨c1, c2⟩ := abs_le.1 (le_refl |cf c l|)
    have a0 := abs_nonneg (cf a l)
    have b0 := abs_nonneg (cf b l)
    have c0 := abs_nonneg (cf c l)
    constructor <;> linarith

/-- the packed pair row of `WLeafQ3B`, without any lane check of the packed number -/
theorem pairR_eq_pack (p : Par) (hp : PF p) (nv : ℕ) (hL : p.L = nv + 1) (a b c : List ℤ)
    (ha : RowFit p a) (hb : RowFit p b) (hc : RowFit p c) (hr : RowFit p (pr nv a b c)) :
    pairR p (packQ p a) (packQ p b) (packQ p c) = packQ p (pr nv a b c) := by
  have ca := packQ_cast p hp a ha
  have cb := packQ_cast p hp b hb
  have cc := packQ_cast p hp c hc
  have cr := packQ_cast p hp _ hr
  have hb2 := b2ones_cast p hp
  have hterm : ∀ l ∈ Finset.range p.L,
      ((cf b l + (p.beta : ℤ)) * ((2 : ℤ) ^ p.W) ^ l + (2 * (p.beta : ℤ)) * ((2 : ℤ) ^ p.W) ^ l)
        - (cf a l + (p.beta : ℤ)) * ((2 : ℤ) ^ p.W) ^ l - (cf c l + (p.beta : ℤ)) * ((2 : ℤ) ^ p.W) ^ l
      = (cf (pr nv a b c) l + (p.beta : ℤ)) * ((2 : ℤ) ^ p.W) ^ l := by
    intro l hl
    have hl' : l < nv + 1 := by have := Finset.mem_range.1 hl; omega
    have e : cf (pr nv a b c) l = cf b l - cf a l - cf c l := by unfold pr; exact cf_mk _ _ _ hl'
    rw [e]; ring
  have key : ((packQ p b : ℕ) : ℤ) + (p.b2ones : ℤ) - (packQ p a : ℕ) - (packQ p c : ℕ)
      = ((packQ p (pr nv a b c) : ℕ) : ℤ) := by
    rw [cb, ca, cc, cr, hb2]
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl hterm
  unfold pairR
  simp only [Nat.sub_eq, Nat.add_eq]
  omega

/-! ### Part C: NAMED HYPOTHESIS (not proved) -/

/-- HYPOTHESIS `RdSoundR5 H p`: the packed measurement reader `readWitR` of `WLeafR.lean` is sound in the sense of `RdSound`.
    It is expected to be FALSE as stated for arbitrary token lists (`k0R` has no lane-overflow checks, so an out-of-range lap token
    gives a wrong packed row); it can only be used for a chunk after the converter has checked the lap ranges.  A verified replacement
    needs runtime checks (see REPORT.md, sec. 5). -/
def RdSoundR5 (H : Hdr) (p : Par) : Prop := RdSound H p (readWitR H p)

/-- conditional soundness of the measurement checker `runChunkR5` -/
theorem runChunkR5_sound_of (H : Hdr) (W L BE MB IB : ℕ) (hok : parOK (mkPar W L BE MB IB) = true)
    (hrd : RdSoundR5 H (mkPar W L BE MB IB))
    (fuel : ℕ) (toks : List ℕ) (T0 n0 : ℕ) (h : runChunkR5 H (mkPar W L BE MB IB) fuel toks T0 n0 = true) :
    ∃ os : List OQ, (∀ x, Box x → Cell ((mkPar W L BE MB IB).L - 1) (rowsOf (mkPar W L BE MB IB) T0 n0) x →
        ∃ o ∈ os, OQholds (mkPar W L BE MB IB) o x) ∧ (∀ o ∈ os, OQok H o) := by
  have hp := pf_mk W L BE MB IB hok
  unfold runChunkR5 at h
  simp only [Bool.and_eq_true] at h
  exact runChunkR_sound H _ hp _ hrd fuel toks T0 n0 h.2

end Delta5.N7acc.Q

#print axioms Delta5.N7acc.Q.dom_leaf
#print axioms Delta5.N7acc.Q.pairR_eq_pack
#print axioms Delta5.N7acc.Q.runChunkR5_sound_of
