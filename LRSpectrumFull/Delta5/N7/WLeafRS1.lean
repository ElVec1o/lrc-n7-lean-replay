import Mathlib
import LRSpectrumFull.Delta5.N7.WLeafRS0

/-!
# N7.WLeafRS1: soundness of the lemma leaf `leafRAux` (K7_AB_LEAN, 2026-12-27)

WRITTEN, NOT COMPILED.  Statement: if `leafRAux p K FT cm n i sl = true`, `K` is a lemma stack valid on the cell `T`
(`KOK p T K`) and the facet table `FT` is the packed facet list `fs` of a witness (`FTok`), then every facet `j` in
`i .. i+n-1` of `fs` that was not cut is `>= 0` on `T` (the cut ones are `>= 0` by the hypothesis `hc`, as in
`leafAux2_sound`).

Proof idea.  The checker never looks at what the lemma rows MEAN (dominance, order relations): it only checks, per facet,
that `facet + 2 * zeroRow = r1 + r2 + r3` as natural numbers for three table rows `r_j` taken from the stack `K` (slot 0 = the
zero row), each `>= XL` (so a genuine row, not an empty digit).  By `sum3_lanes` the lanes add up, so by `evalRow_add3`
`facet = r1 + r2 + r3` as affine forms; each `r_j >= 0` on the cell by `KOK`.  `dom_leaf` (WLeafRS3) is the mathematical
reason the converter can find such slots; it is not needed for soundness.
-/

namespace Delta5.N7acc.Q
open Delta5.N7acc

theorem leafRAux_sound (p : Par) (hp : PF p) (FT nfs : ℕ) (fs : List (List ℤ)) (hft : FTok p FT nfs fs)
    (T cm : ℕ) (hT : ValidT p T) (K : ℕ) (hK : KOK p T K)
    (hc : ∀ j < nfs, cm.testBit j = true → ∀ x, Box x → CellT p T x → 0 ≤ evalRow (p.L - 1) (fs.getD j []) x) :
    ∀ (n i sl : ℕ), leafRAux p K FT cm n i sl = true → i + n ≤ nfs →
      ∀ x, Box x → CellT p T x → ∀ j, i ≤ j → j < i + n → 0 ≤ evalRow (p.L - 1) (fs.getD j []) x := by
  intro n
  induction n with
  | zero => intro i sl _ _ x _ _ j h1 h2; omega
  | succ n ih =>
    intro i sl h hle x hx hcell j h1 h2
    unfold leafRAux at h
    split at h
    · rename_i hb
      rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
      · exact hc i (by omega) ((beq_testBit cm i).1 hb) x hx hcell
      · exact ih (Nat.succ i) sl h (by omega) x hx hcell j hlt (by omega)
    · dsimp only at h
      generalize hr1 : rowK p K (Nat.mod sl 65536) = r1 at h
      generalize hr2 : rowK p K (Nat.mod (Nat.shiftRight sl 16) 65536) = r2 at h
      generalize hr3 : rowK p K (Nat.mod (Nat.shiftRight sl 32) 65536) = r3 at h
      split at h
      · rename_i hk
        rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
        · simp only [Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, Nat.add_eq, Nat.mul_eq] at hk
          obtain ⟨⟨⟨hg1, hg2⟩, hg3⟩, hsum⟩ := hk
          have hrk1 := rowK_ok p hp K hK.1 (Nat.mod sl 65536) (by rw [hr1]; exact hg1)
          have hrk2 := rowK_ok p hp K hK.1 (Nat.mod (Nat.shiftRight sl 16) 65536) (by rw [hr2]; exact hg2)
          have hrk3 := rowK_ok p hp K hK.1 (Nat.mod (Nat.shiftRight sl 32) 65536) (by rw [hr3]; exact hg3)
          rw [hr1] at hrk1
          rw [hr2] at hrk2
          rw [hr3] at hrk3
          obtain ⟨hv1, he1⟩ := hrk1
          obtain ⟨hv2, he2⟩ := hrk2
          obtain ⟨hv3, he3⟩ := hrk3
          obtain ⟨_, hfv, hfdec, _⟩ := ftok_facet p hp hft i (by omega)
          have hlan := sum3_lanes p hp r1 r2 r3 (facetQ p FT i) hv1 hv2 hv3 hfv hsum
          have hcl : CellT p K x := hK.2 x hx hcell
          have hev : evalRow (p.L - 1) (decRow p (facetQ p FT i)) x =
              evalRow (p.L - 1) (decRow p r1) x + evalRow (p.L - 1) (decRow p r2) x
                + evalRow (p.L - 1) (decRow p r3) x := by
            apply evalRow_add3
            intro t ht
            have htl : t < p.L := by have := hp.hL1; omega
            rw [cf_decRow p _ t htl, cf_decRow p _ t htl, cf_decRow p _ t htl, cf_decRow p _ t htl]
            have h' : ((dg (2 ^ p.W) r1 t + dg (2 ^ p.W) r2 t + dg (2 ^ p.W) r3 t : ℕ) : ℤ)
                = ((dg (2 ^ p.W) (facetQ p FT i) t + 2 * p.beta : ℕ) : ℤ) := by
              exact_mod_cast hlan t htl
            push_cast at h'
            linarith
          rw [hfdec] at hev
          rw [hev]
          have := he1 x hx hcl
          have := he2 x hx hcl
          have := he3 x hx hcl
          linarith
        · exact ih (Nat.succ i) (Nat.shiftRight sl 48) h (by omega) x hx hcell j hlt (by omega)
      · simp at h

end Delta5.N7acc.Q

#print axioms Delta5.N7acc.Q.leafRAux_sound
