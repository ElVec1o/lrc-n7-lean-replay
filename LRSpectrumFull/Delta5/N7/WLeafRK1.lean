import Mathlib
import LRSpectrumFull.Delta5.N7.WLeafRK0
import LRSpectrumFull.Delta5.N7.M1.RH.RH2

/-!
# N7.WLeafRK1: the mixed walker with a kind-2 dictionary (CHUNK_COST, 2027-01-02)

`WLeafRK0` reads every kind-2 (cluster) witness inline with the verified reader `readWitQ3V`; measured cost about 0.3 s of kernel time
per kind-2 node, while a split item has only a few dozen DISTINCT kind-2 witnesses (83 for dd718387, reuse about 550).
`readWitRK2` reads kind-0 witnesses inline exactly as `readWitRK` (first token 0, packed reader with extension digits) and kind-2 witnesses
through the verified dictionary of `RH2` (`rdDict`): first token `j + 1` selects entry `j`.  Every entry is checked ONCE by the closed
Bool `DTW.chk` (`entChk` runs `readWitQ3V`).  The dictionary entry carries no extension digits; as in `readWitRK` that is checked at run
time (`facetQ p FT n = 0`), so the dominance leaf (flag 6, guarded by `0 < facetQ`) can never be taken on a dictionary witness.
`chunk_closedRK2` has the same conclusion as `chunk_closedRK`; the only new hypothesis is the closed Bool `DTW.chk H U p D = true`.
-/

namespace Delta5.N7acc.M1
open Delta5.N7acc Delta5.N7acc.Q

def readWitRK2 (H : Hdr) (U : List ℕ) (p : Par) (D : DTW) (ts : List ℕ) : Option (ℕ × ℕ × List ℕ) :=
  match ts with
  | 0 :: _ => readWitRDV H U p ts
  | j1 :: r =>
    match rdDict D (Nat.sub j1 1 :: r) with
    | some (FT, n, r') => if Nat.beq (facetQ p FT n) 0 then some (FT, n, r') else none
    | none => none
  | [] => none

theorem rk2_dict (H : Hdr) (U : List ℕ) (p : Par) (D : DTW) (hD : D.All (EntOK H U p)) (j1 : ℕ) (r : List ℕ)
    (FT nfs : ℕ) (ts' : List ℕ)
    (h : (match rdDict D (Nat.sub j1 1 :: r) with
      | some (FT, n, r') => if Nat.beq (facetQ p FT n) 0 then some (FT, n, r') else none
      | none => none) = some (FT, nfs, ts')) :
    ∃ wt, LeafV H U (wt.fs H.nv) ∧ FTok p FT nfs (wt.fs H.nv) ∧ (facetQ p FT nfs ≠ 0 → ExtOK p H.nv FT nfs wt) := by
  cases hr : rdDict D (Nat.sub j1 1 :: r) with
  | none => rw [hr] at h; simp at h
  | some q =>
    obtain ⟨FT', n, r'⟩ := q
    rw [hr] at h
    simp only [] at h
    by_cases hb : Nat.beq (facetQ p FT' n) 0 = true
    · rw [if_pos hb] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      obtain ⟨fs, hv, hft⟩ := rdSoundW_dict H U p D hD _ FT' n r' hr
      obtain ⟨ts0, wt, ts0', hrd, hfs⟩ := hv
      subst hfs
      exact ⟨wt, ⟨ts0, wt, ts0', hrd, rfl⟩, hft, fun hne => absurd (Nat.eq_of_beq_eq_true hb) hne⟩
    · rw [if_neg hb] at h; simp at h

theorem rdSoundWK_readWitRK2 (H : Hdr) (U : List ℕ) (p : Par) (hp : PF p) (hH : hdrOKV H p = true)
    (D : DTW) (hD : D.All (EntOK H U p)) :
    RdSoundWK H U p (readWitRK2 H U p D) := by
  intro ts FT nfs ts' h
  unfold readWitRK2 at h
  cases ts with
  | nil => simp at h
  | cons t ts1 =>
    cases t with
    | zero =>
      obtain ⟨wt, hl, hft, hex⟩ := rdSoundWD_readWitRDV H U p hp hH (0 :: ts1) FT nfs ts' h
      exact ⟨wt, hl, hft, fun _ => hex⟩
    | succ t' => exact rk2_dict H U p D hD (t' + 1) ts1 FT nfs ts' h

/-- the executable checker of a chunk -/
def runChunkRK2 (H : Hdr) (U : List ℕ) (p : Par) (D : DTW) (fuel : ℕ) (toks : List ℕ) (T0 n0 : ℕ) (hs : List ℕ) : Bool :=
  hdrOKV H p && runChunkDkB (readWitRK2 H U p D) p fuel toks T0 n0 hs

/-- the chunk theorem: same conclusion as `chunk_closedRK`; the dictionary is one closed Bool `hD` -/
theorem chunk_closedRK2 (H : Hdr) (hH : HdrOK H) (U : List ℕ) (hC : CascOKOn H U) (p : Par) (hp : PF p)
    (hL : p.L = H.nv + 1) (D : DTW) (hD : DTW.chk H U p D = true) (fuel : ℕ) (toks : List ℕ) (T0 n0 : ℕ) (hs : List ℕ)
    (h : runChunkRK2 H U p D fuel toks T0 n0 hs = true)
    (hch : ∀ T ∈ hs, Good p (GoalW H) T) : Good p (GoalW H) T0 := by
  unfold runChunkRK2 at h
  simp only [Bool.and_eq_true] at h
  exact chunk_closedDk H hH U hC p hp hL _ (rdSoundWK_readWitRK2 H U p hp h.1 D (DTW.all_of_chk H U p hp D hD)) fuel toks T0 n0 hs
    (runChunkDkB_sound _ p fuel toks T0 n0 hs h.2) hch

end Delta5.N7acc.M1

#print axioms Delta5.N7acc.M1.rdSoundWK_readWitRK2
#print axioms Delta5.N7acc.M1.chunk_closedRK2
