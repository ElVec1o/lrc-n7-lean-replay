import Mathlib
import LRSpectrumFull.Delta5.N7.WLeafQ2L

/-!
# N7.WLeafQ2M: soundness of the walker `walkQ2`/`loopQ2` (LEAN_WLEAFQ2, 2026-12-26)

Conclusion (as in `WLeaf.runChunk_sound`): every point of the box inside the cell lies in the region of a leaf (all facets of a
witness `>= 0`, the facet list being `Wit.fs` of a witness read by `readWit`), on a degenerate hyperplane, or in the cell of a hole.
-/

namespace Delta5.N7acc.Q
open Delta5.N7acc

/-- the facet table `FT` holds exactly the packed rows of `fs` -/
structure FTok (p : Par) (FT nfs : ℕ) (fs : List (List ℤ)) : Prop where
  len : nfs = fs.length
  fit : ∀ r ∈ fs, RowFit p r
  slot : ∀ i < nfs, dg p.X FT i = rowNatQ p (fs.getD i [])

inductive OQ
  | leaf (fs : List (List ℤ))
  | degen (r : List ℤ)
  | hole (T id : ℕ)

def OQholds (p : Par) : OQ → (ℕ → ℝ) → Prop
  | .leaf fs, x => ∀ f ∈ fs, 0 ≤ evalRow (p.L - 1) f x
  | .degen r, x => evalRow (p.L - 1) r x = 0
  | .hole T _, x => CellT p T x

def SemQ (p : Par) (T : ℕ) (os : List OQ) : Prop :=
  ∀ x : ℕ → ℝ, Box x → CellT p T x → ∃ o ∈ os, OQholds p o x

/-- leaf outputs are facet lists of witnesses -/
def OQok (H : Hdr) : OQ → Prop
  | .leaf fs => ∃ ts wt ts', readWit H ts = some (wt, ts') ∧ fs = wt.fs H.nv
  | _ => True

def RdSound (H : Hdr) (p : Par) (rd : List ℕ → Option (ℕ × ℕ × List ℕ)) : Prop :=
  ∀ ts FT nfs ts', rd ts = some (FT, nfs, ts') → ∃ wt, readWit H ts = some (wt, ts') ∧ FTok p FT nfs (wt.fs H.nv)

lemma decRow_mod (p : Par) (hp : PF p) (f : ℕ) : decRow p (f % p.XL) = decRow p f := by
  unfold decRow
  apply List.map_congr_left
  intro l hl
  have hl' := List.mem_range.1 hl
  rw [hp.hXL, dg_mod_pow _ _ _ _ (by positivity) hl']

lemma ftok_facet (p : Par) (hp : PF p) {FT nfs : ℕ} {fs : List (List ℤ)} (h : FTok p FT nfs fs) (i : ℕ) (hi : i < nfs) :
    facetQ p FT i = rowNatQ p (fs.getD i []) ∧ ValidRow p (facetQ p FT i) ∧ decRow p (facetQ p FT i) = fs.getD i [] ∧
      decRow p (Nat.mod (facetQ p FT i) p.XL) = fs.getD i [] := by
  have hmem : fs.getD i [] ∈ fs := by
    rw [List.getD_eq_getElem _ _ (by rw [← h.len]; exact hi)]; exact List.getElem_mem _
  have hfit := h.fit _ hmem
  have e : facetQ p FT i = rowNatQ p (fs.getD i []) := by rw [facetQ_eq p hp]; exact h.slot i hi
  refine ⟨e, ?_, ?_, ?_⟩
  · rw [e]; exact validRow_rowNatQ p hp _ hfit
  · rw [e]; exact decRow_rowNatQ p hp _ hfit
  · show decRow p (facetQ p FT i % p.XL) = _
    rw [decRow_mod p hp, e]; exact decRow_rowNatQ p hp _ hfit

lemma testBit_cm_update (cm idx j : ℕ) :
    (Nat.lor cm (Nat.shiftLeft 1 idx)).testBit j = true ↔ cm.testBit j = true ∨ j = idx := by
  show (cm ||| (1 <<< idx)).testBit j = true ↔ _
  rw [Nat.testBit_or, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
  simp only [Bool.or_eq_true, decide_eq_true_eq]
  exact or_congr_right eq_comm

lemma beq_testBit (cm i : ℕ) : Nat.beq (Nat.mod (Nat.shiftRight cm i) 2) 1 = true ↔ cm.testBit i = true := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  simp only [Nat.beq_eq, decide_eq_true_eq]
  rw [shr_eq]; rfl

/-- `b2ones - f mod XL` evaluates as the negated row -/
lemma negG_eval (p : Par) (hp : PF p) (f : ℕ) (hf : ∀ l < p.L, dg (2 ^ p.W) f l < 2 ^ (p.BE + 1)) (x : ℕ → ℝ) :
    evalRow (p.L - 1) (decRow p (p.b2ones - f % p.XL)) x = - evalRow (p.L - 1) (decRow p f) x := by
  obtain ⟨hd, hlt, hle⟩ := negRow_dg p hp f hf
  have hL1 := hp.hL1
  have hbe : (p.beta : ℤ) * 2 = ((2 ^ (p.BE + 1) : ℕ) : ℤ) := by rw [hp.hbeta, pow_succ]; push_cast; ring
  have key : ∀ t < p.L - 1 + 1, cf (decRow p (p.b2ones - f % p.XL)) t = cf (rneg (p.L - 1) (decRow p f)) t := by
    intro t ht
    have htl : t < p.L := by omega
    rw [cf_decRow p _ t htl, hd t htl]
    have hmk : cf (rneg (p.L - 1) (decRow p f)) t = - cf (decRow p f) t := by
      unfold rneg; exact cf_mk _ _ _ ht
    rw [hmk, cf_decRow p _ t htl]
    have hle' := (hf t htl).le
    have : (((2 ^ (p.BE + 1) - dg (2 ^ p.W) f t : ℕ)) : ℤ) = ((2 ^ (p.BE + 1) : ℕ) : ℤ) - (dg (2 ^ p.W) f t : ℤ) := by
      push_cast [Nat.cast_sub hle']; ring
    rw [this]; push_cast at hbe ⊢; linarith
  rw [evalRow_congr _ _ _ key x, eval_rneg]

/-- the leaf loop -/
theorem leafAux2_sound (p : Par) (hp : PF p) (FT nfs : ℕ) (fs : List (List ℤ)) (hft : FTok p FT nfs fs) (T cm : ℕ) (hT : ValidT p T)
    (hc : ∀ j < nfs, cm.testBit j = true → ∀ x, Box x → CellT p T x → 0 ≤ evalRow (p.L - 1) (fs.getD j []) x) :
    ∀ (n i : ℕ) (ts ts' : List ℕ), leafAux2 p T FT cm n i ts = some ts' → i + n ≤ nfs →
      ∀ x, Box x → CellT p T x → ∀ j, i ≤ j → j < i + n → 0 ≤ evalRow (p.L - 1) (fs.getD j []) x := by
  intro n
  induction n with
  | zero => intro i ts ts' _ _ x _ _ j h1 h2; omega
  | succ n ih =>
    intro i ts ts' h hle x hx hcell j h1 h2
    unfold leafAux2 at h
    by_cases hb : Nat.beq (Nat.mod (Nat.shiftRight cm i) 2) 1 = true
    · rw [if_pos hb] at h
      rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
      · exact hc i (by omega) ((beq_testBit cm i).1 hb) x hx hcell
      · exact ih (Nat.succ i) ts ts' h (by omega) x hx hcell j hlt (by omega)
    · rw [if_neg hb] at h
      cases ts with
      | nil => simp at h
      | cons F ts1 =>
        simp only [] at h
        by_cases hk : fkQ p T (Nat.mod (facetQ p FT i) p.XL) F = true
        · rw [if_pos hk] at h
          rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
          · have hs := fkQ_sound p hp T _ F hT hk x hx hcell
            have := (ftok_facet p hp hft i (by omega)).2.2.2
            rw [this] at hs; exact hs
          · exact ih (Nat.succ i) ts1 ts' h (by omega) x hx hcell j hlt (by omega)
        · rw [if_neg hk] at h; simp at h

end Delta5.N7acc.Q
