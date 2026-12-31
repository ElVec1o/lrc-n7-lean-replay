import Mathlib
import LRSpectrumFull.Delta5.N7.WLeafRV10

/-!
# N7.WLeafRV11: unconditional soundness of `runChunkR5V`, and the falsity of `RdSoundR5` (RDSOUND_R5)
-/

namespace Delta5.N7acc.Q
open Delta5.N7acc

/-- UNCONDITIONAL soundness of the fast packed checker (no hypothesis on the reader) -/
theorem runChunkR5V_sound (H : Hdr) (W L BE MB IB : ℕ) (hok : parOK (mkPar W L BE MB IB) = true)
    (fuel : ℕ) (toks : List ℕ) (T0 n0 : ℕ) (h : runChunkR5V H (mkPar W L BE MB IB) fuel toks T0 n0 = true) :
    ∃ os : List OQ, (∀ x, Box x → Cell ((mkPar W L BE MB IB).L - 1) (rowsOf (mkPar W L BE MB IB) T0 n0) x →
        ∃ o ∈ os, OQholds (mkPar W L BE MB IB) o x) ∧ (∀ o ∈ os, OQok H o) := by
  have hp := pf_mk W L BE MB IB hok
  unfold runChunkR5V at h
  simp only [Bool.and_eq_true] at h
  exact runChunkR_sound H _ hp _ (rdSound_readWitRV H _ hp h.1) fuel toks T0 n0 h.2

/-- a header that passes `hdrOKR` -/
def Hcx : Hdr := { nv := 3, n := 3, sc := 2, unit := true, wins := [(1, 0, 0)], lists := [] }

lemma hcx_hdrOKR : hdrOKR Hcx = true := by decide

lemma hcx_par : parOK (mkPar 40 4 10 10 4) = true := by decide

lemma hcx_reads : (readWitR Hcx (mkPar 40 4 10 10 4) [0, 1, 1, 0, 2000]).isSome = true := by decide +kernel

lemma hcx_bad : ((readWit Hcx [0, 1, 1, 0, 2000]).map
    (fun r => ((r.1.fs 3).any (fun x => decide ((1024 : ℤ) ≤ |cf x 1|))))) = some true := by decide +kernel

/-- `RdSoundR5` is FALSE for a header accepted by `hdrOKR` (one lap token outside the lane range) -/
theorem not_rdSoundR5 : ¬ RdSoundR5 Hcx (mkPar 40 4 10 10 4) := by
  intro h
  obtain ⟨⟨FT, nf, ts'⟩, hs⟩ := Option.isSome_iff_exists.1 hcx_reads
  obtain ⟨wt, hrw, hft⟩ := h _ _ _ _ hs
  have hb := hcx_bad
  rw [hrw] at hb
  simp only [Option.map_some, Option.some.injEq, List.any_eq_true, decide_eq_true_eq] at hb
  obtain ⟨r, hr, hge⟩ := hb
  have hfit := (hft.fit r hr).2 1 (by simp [mkPar])
  have hbeta : ((mkPar 40 4 10 10 4).beta : ℤ) = 1024 := by simp [mkPar]
  rw [hbeta] at hfit
  linarith

end Delta5.N7acc.Q

#print axioms Delta5.N7acc.Q.runChunkR5V_sound
#print axioms Delta5.N7acc.Q.not_rdSoundR5
