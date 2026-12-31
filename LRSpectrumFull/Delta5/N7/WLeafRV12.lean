import Mathlib
import LRSpectrumFull.Delta5.N7.WLeafRV11
import LRSpectrumFull.Delta5.N7.M1.RH.RH2

/-!
# N7.WLeafRV12: the verified packed reader inside the hole-carrying St7R chunk walker (ST7R_R5V)

`readWitRVV` guards `readWitRV` (WLeafRV9) with the walker guard `wguard` exactly as `readWitQ3V` does (M1A), so that
`RdSoundV` follows from `rdSound_readWitRV` (WLeafRV10, header facts `hdrOKV`).  `chunk_closedRV` is the analogue of
`chunk_closedRH4` with that reader; kind-2 witnesses are not read by `readWitRV` (the chunk is rejected, never accepted wrongly).
No new hypothesis beyond `hC` of `chunk_closedRH4`; `hdrOKV H p = true` is part of the closed Boolean.
-/

namespace Delta5.N7acc.M1
open Delta5.N7acc Delta5.N7acc.Q

/-- the packed reader behind the walker guard -/
def readWitRVV (H : Hdr) (U : List ℕ) (p : Par) (ts : List ℕ) : Option (ℕ × ℕ × List ℕ) :=
  if wguard H U ts = true then readWitRV H p ts else none

theorem rdSoundV_readWitRVV (H : Hdr) (U : List ℕ) (p : Par) (hp : PF p) (hH : hdrOKV H p = true) :
    RdSoundV H U p (readWitRVV H U p) := by
  intro ts FT nfs ts' h
  unfold readWitRVV at h
  by_cases hg : wguard H U ts = true
  · rw [if_pos hg] at h
    obtain ⟨wt, hr, hft⟩ := rdSound_readWitRV H p hp hH ts FT nfs ts' h
    refine ⟨wt, ?_, hft⟩
    unfold readWitV
    rw [if_pos hg]
    exact hr
  · rw [if_neg hg] at h
    simp at h

/-- the executable checker: header facts once, then the chunk walk with the packed reader -/
def runChunkRV (H : Hdr) (U : List ℕ) (p : Par) (fuel : ℕ) (toks : List ℕ) (T0 n0 : ℕ) (hs : List ℕ) : Bool :=
  hdrOKV H p && runChunkRHB (readWitRVV H U p) p fuel toks T0 n0 hs

/-- the chunk theorem for the packed reader: same conclusion as `chunk_closedRH4` -/
theorem chunk_closedRV (H : Hdr) (hH : HdrOK H) (U : List ℕ) (hC : CascOKOn H U) (p : Par) (hp : PF p)
    (hL : p.L = H.nv + 1) (fuel : ℕ) (toks : List ℕ) (T0 n0 : ℕ) (hs : List ℕ)
    (h : runChunkRV H U p fuel toks T0 n0 hs = true)
    (hch : ∀ T ∈ hs, Good p (GoalW H) T) : Good p (GoalW H) T0 := by
  unfold runChunkRV at h
  simp only [Bool.and_eq_true] at h
  exact chunk_closedRH H hH U hC p hp hL _ (rdSoundW_of_V H U p _ (rdSoundV_readWitRVV H U p hp h.1)) fuel toks T0 n0 hs
    (runChunkRHB_sound _ p fuel toks T0 n0 hs h.2) hch

end Delta5.N7acc.M1

#print axioms Delta5.N7acc.M1.rdSoundV_readWitRVV
#print axioms Delta5.N7acc.M1.chunk_closedRV
