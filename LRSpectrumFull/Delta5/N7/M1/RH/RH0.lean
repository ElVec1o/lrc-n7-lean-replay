import Mathlib
import LRSpectrumFull.Delta5.N7.M1.M1D
import LRSpectrumFull.Delta5.N7.WLeafRS3

/-!
# N7.M1.RH.RH0: the merged walker `walkRH` (WALK_RH, 2026-12-27, Sonnet 5.5)

Definitions only (soundness: `RH1.lean`).  Merge of `walkH` (M1/Walk.lean: returns the hole cells, tag 11, `LeafV` leaves)
with `walkR` (WLeafR.lean: lemma tag 6 with the lemma stack `K`, leaf flags 4 and 5).

* tag 6 `Hl`: `lemR` pushes a lemma row on `K` (a parameter, so it is restored when a child returns);
* tags 2, 5, 11: cuts, `K` passed unchanged to the child and the continuation;
* leaf flag 0: `leafQ`; flag 4: `leafRAux` (every uncut facet is a sum of three lemma rows); flag 5: empty cell (no hole);
  flag 2: nested walk; flag 1 (degenerate close): rejected.
* hole tag 4 returns `[T]`.
Reader hypothesis: `RdSoundW` (existential: the table `FT` encodes some `fs` with `LeafV H U fs`).
-/

namespace Delta5.N7acc.M1
open Delta5.N7acc Delta5.N7acc.Q

/-- existential reader hypothesis: whatever the reader returns encodes a guarded witness table -/
def RdSoundW (H : Hdr) (U : List ℕ) (p : Par) (rd : List ℕ → Option (ℕ × ℕ × List ℕ)) : Prop :=
  ∀ ts FT nfs ts', rd ts = some (FT, nfs, ts') → ∃ fs, LeafV H U fs ∧ FTok p FT nfs fs

theorem rdSoundW_of_V (H : Hdr) (U : List ℕ) (p : Par) (rd : List ℕ → Option (ℕ × ℕ × List ℕ))
    (h : RdSoundV H U p rd) : RdSoundW H U p rd := by
  intro ts FT nfs ts' hr
  obtain ⟨wt, hrw, hft⟩ := h ts FT nfs ts' hr
  exact ⟨wt.fs H.nv, ⟨ts, wt, ts', hrw, rfl⟩, hft⟩

mutual
def walkRH (rd : List ℕ → Option (ℕ × ℕ × List ℕ)) (p : Par) :
    ℕ → List ℕ → ℕ → ℕ → Option (List ℕ × List ℕ)
  | 0, _, _, _ => none
  | _ + 1, [], _, _ => none
  | fuel + 1, t :: ts, T, K =>
    if t = 6 then
      match ts with
      | Hl :: ts' =>
        match lemR p T K Hl with
        | none => none
        | some K' => walkRH rd p fuel ts' T K'
      | [] => none
    else if t = 4 then
      match ts with
      | _ :: ts' => some (ts', [T])
      | [] => none
    else if t = 1 then
      match rd ts with
      | none => none
      | some (FT, nfs, ts') => loopRH rd p fuel FT nfs T K 0 ts'
    else none

def loopRH (rd : List ℕ → Option (ℕ × ℕ × List ℕ)) (p : Par) :
    ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → Option (List ℕ × List ℕ)
  | 0, _, _, _, _, _, _ => none
  | _ + 1, _, _, _, _, _, [] => none
  | fuel + 1, FT, nfs, T, K, cm, t :: ts =>
    if t = 6 then
      match ts with
      | Hl :: ts' =>
        match lemR p T K Hl with
        | none => none
        | some K' => loopRH rd p fuel FT nfs T K' cm ts'
      | [] => none
    else if t = 2 then
      match ts with
      | idx :: ts' =>
        if Nat.blt idx nfs then
          if rowOKQ p (facetQ p FT idx) && rowOKQ p (negRowQ p (facetQ p FT idx)) then
            match walkRH rd p fuel ts' (cutRow p T (negRowQ p (facetQ p FT idx))) K with
            | none => none
            | some (ts'', h1) =>
              match loopRH rd p fuel FT nfs (cutRow p T (facetQ p FT idx)) K
                  (Nat.lor cm (Nat.shiftLeft 1 idx)) ts'' with
              | none => none
              | some (ts3, h2) => some (ts3, h1 ++ h2)
          else none
        else none
      | [] => none
    else if t = 11 then
      match ts with
      | idx :: e :: ts' =>
        if Nat.blt idx nfs then
          if fitRowB p (shRow p FT idx e) && rowOKQ p (negRowQ p (shF p FT idx e)) then
            match walkRH rd p fuel ts' (cutRow p T (negRowQ p (shF p FT idx e))) K with
            | none => none
            | some (ts'', h1) =>
              match loopRH rd p fuel FT nfs (cutRow p T (shF p FT idx e)) K
                  (Nat.lor cm (Nat.shiftLeft 1 idx)) ts'' with
              | none => none
              | some (ts3, h2) => some (ts3, h1 ++ h2)
          else none
        else none
      | _ => none
    else if t = 5 then
      match ts with
      | idx :: F :: ts' =>
        if Nat.blt idx nfs then
          if rowOKQ p (facetQ p FT idx) && fkQ p T (Nat.mod (facetQ p FT idx) p.XL) F then
            loopRH rd p fuel FT nfs (cutRow p T (facetQ p FT idx)) K (Nat.lor cm (Nat.shiftLeft 1 idx)) ts'
          else none
        else none
      | _ => none
    else if t = 3 then
      match ts with
      | flag :: ts' =>
        if flag = 0 then
          match leafQ p T FT cm nfs ts' with
          | none => none
          | some ts'' => some (ts'', [])
        else if flag = 4 then
          match ts' with
          | SL :: ts'' =>
            if leafRAux p K FT cm nfs 0 (Nat.shiftRight SL 32) then some (ts'', []) else none
          | [] => none
        else if flag = 5 then
          match ts' with
          | F :: ts'' => if (Nat.beq (Nat.mod F 4) 2 && fkQ p T 0 F) = true then some (ts'', []) else none
          | [] => none
        else if flag = 2 then walkRH rd p fuel ts' T K
        else none
      | [] => none
    else none
end

/-- a chunk: start table check, whole token list consumed, output = the hole cells -/
def runChunkRH (rd : List ℕ → Option (ℕ × ℕ × List ℕ)) (p : Par) (fuel : ℕ) (toks : List ℕ) (T0 n0 : ℕ) :
    Option (List ℕ) :=
  if tableOKQ p T0 n0 = true then
    match walkRH rd p fuel toks T0 0 with
    | some ([], hs) => some hs
    | _ => none
  else none

/-- structural Boolean equality of natural number lists (`Nat.beq`) -/
def listBeq : List ℕ → List ℕ → Bool
  | [], [] => true
  | a :: as, b :: bs => Nat.beq a b && listBeq as bs
  | _, _ => false

/-- the Bool wrapper: the chunk checks and its hole list is exactly `hs` -/
def runChunkRHB (rd : List ℕ → Option (ℕ × ℕ × List ℕ)) (p : Par) (fuel : ℕ) (toks : List ℕ) (T0 n0 : ℕ)
    (hs : List ℕ) : Bool :=
  match runChunkRH rd p fuel toks T0 n0 with
  | some hs' => listBeq hs' hs
  | none => false

/-- the executable checker with the guarded verified hybrid reader -/
def runChunkRH4 (H : Hdr) (U : List ℕ) (p : Par) (fuel : ℕ) (toks : List ℕ) (T0 n0 : ℕ) (hs : List ℕ) : Bool :=
  runChunkRHB (readWitQ3V H U p) p fuel toks T0 n0 hs

end Delta5.N7acc.M1
