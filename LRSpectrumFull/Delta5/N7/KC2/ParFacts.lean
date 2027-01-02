import Mathlib
import LRSpectrumFull.Delta5.N7.KC2.LeafFinal

/-!
# N7.KC2.ParFacts: the concrete St7R parameters (KC2_IMPL, 2027-01-02)
`PAR = KC2.mkPar 88 13 12 54 7 7 9 13 ...` against `Q.mkPar 88 13 12 54 7`: `PF`, `parOK`, `Compat`, `Z2`, and the chunk theorem for them.
-/

namespace KC2
open Delta5.N7acc Delta5.N7acc.Q Delta5.N7acc.M1

theorem parOK_PAR : parOK (Q.mkPar 88 13 12 54 7) = true := by decide +kernel

theorem pf_PAR : PF (Q.mkPar 88 13 12 54 7) := pf_mk 88 13 12 54 7 parOK_PAR

theorem Z2_PAR : PAR.Z2 = 2 * ((Q.mkPar 88 13 12 54 7).bones + (Q.mkPar 88 13 12 54 7).XL) := by
  unfold PAR mkPar Q.mkPar; decide +kernel

/-- the chunk theorem of KC2 for the St7R parameters, modulo `LeafBuild` (which also carries the window decoding `PAR_wins`) -/
theorem chunk_closedKC_PAR (H : Hdr) (hH : HdrOK H) (U : List ℕ) (hC : CascOKOn H U)
    (hL : (Q.mkPar 88 13 12 54 7).L = H.nv + 1) (hb : LeafBuild H U PAR (Q.mkPar 88 13 12 54 7))
    (toks : List ℕ) (T0 n0 : ℕ) (hs : List ℕ)
    (h : runChunkKC PAR toks T0 n0 hs = true)
    (hch : ∀ T ∈ hs, Good (Q.mkPar 88 13 12 54 7) (GoalW H) T) : Good (Q.mkPar 88 13 12 54 7) (GoalW H) T0 :=
  chunk_closedKC_of_build H hH U hC _ pf_PAR hL parOK_PAR PAR compat_PAR Z2_PAR hb toks T0 n0 hs h hch

end KC2

#print axioms KC2.pf_PAR
#print axioms KC2.Z2_PAR
#print axioms KC2.chunk_closedKC_PAR
