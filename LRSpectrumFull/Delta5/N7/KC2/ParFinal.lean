import Mathlib
import LRSpectrumFull.Delta5.N7.KC2.Rows13
import LRSpectrumFull.Delta5.N7.KC2.ParFacts

/-!
# N7.KC2.ParFinal: the KC2 chunk theorem for St7R with no leaf hypothesis (KC2_IMPL round 2, 2027-01-02)

`chunk_closedKC_PAR'` has the hypotheses of `chunk_closedRD` for `Q.mkPar 88 13 12 54 7` plus `H = hdrSt7R`.
The extra equation replaces the runtime check `hdrOKV` that `runChunkRD` performs: the windows of the header are embedded in `PAR` (fields `WJ WA WB`, `NW = 13`),
so `runChunkKC` does not read them from `H`, and soundness needs `H.wins` to be the table baked into `PAR` (`PAR_wins`, by kernel evaluation).
-/

namespace KC2
open Delta5.N7acc Delta5.N7acc.Q Delta5.N7acc.M1

theorem hdrOKV_PAR : hdrOKV hdrSt7R (Q.mkPar 88 13 12 54 7) = true := by decide +kernel

theorem hdrfacts_PAR : HdrFacts hdrSt7R (Q.mkPar 88 13 12 54 7) := hdrOKV_facts _ _ hdrOKV_PAR

theorem unit_PAR : hdrSt7R.unit = false := by decide +kernel

theorem compat2_PAR : Compat2 PAR (Q.mkPar 88 13 12 54 7) hdrSt7R := by
  unfold PAR mkPar Q.mkPar hdrSt7R
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

def winCheck (kp : KC2.Par) (H : Hdr) : Bool :=
  (List.range kp.NW).all fun w =>
    match H.wins[w]? with
    | none => false
    | some (j, a, b) =>
      decide (0 < j) && Nat.beq (fld kp.WJ w) j.toNat &&
        decide ((fld kp.WA w : ℤ) = a + 64) && decide ((fld kp.WB w : ℤ) = b + 64)

theorem winCheck_PAR : winCheck PAR hdrSt7R = true := by
  unfold winCheck PAR mkPar hdrSt7R; decide +kernel

theorem PAR_wins : WinOK PAR hdrSt7R := by
  intro w hw
  have h := winCheck_PAR
  unfold winCheck at h
  rw [List.all_eq_true] at h
  have := h w (List.mem_range.2 hw)
  cases hwin : hdrSt7R.wins[w]? with
  | none => rw [hwin] at this; simp at this
  | some t =>
    obtain ⟨j, a, b⟩ := t
    rw [hwin] at this
    simp only [Bool.and_eq_true, decide_eq_true_eq, Nat.beq_eq] at this
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := this
    exact ⟨j, a, b, rfl, h1, h2, h3, h4⟩

theorem leafBuild_PAR (U : List ℕ) : LeafBuild hdrSt7R U PAR (Q.mkPar 88 13 12 54 7) :=
  leafBuild_gen hdrSt7R U _ PAR pf_PAR compat_PAR compat2_PAR PAR_wins hdrfacts_PAR unit_PAR

/-- the KC2 chunk theorem for St7R: same hypotheses as `chunk_closedRD`, plus `H = hdrSt7R`; no leaf hypothesis left -/
theorem chunk_closedKC_PAR' (H : Hdr) (hH : HdrOK H) (hHd : H = hdrSt7R) (U : List ℕ) (hC : CascOKOn H U)
    (hL : (Q.mkPar 88 13 12 54 7).L = H.nv + 1)
    (toks : List ℕ) (T0 n0 : ℕ) (hs : List ℕ)
    (h : runChunkKC PAR toks T0 n0 hs = true)
    (hch : ∀ T ∈ hs, Good (Q.mkPar 88 13 12 54 7) (GoalW H) T) : Good (Q.mkPar 88 13 12 54 7) (GoalW H) T0 := by
  subst hHd
  exact chunk_closedKC_PAR hdrSt7R hH U hC hL (leafBuild_PAR U) toks T0 n0 hs h hch

end KC2

#print axioms KC2.leafBuild_gen
#print axioms KC2.leafBuild_PAR
#print axioms KC2.chunk_closedKC_PAR'
