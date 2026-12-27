import Mathlib
import LRSpectrumFull.Delta5.N7.WLeafQ2K

/-!
# N7.WLeafQ2L: the walker (LEAN_WLEAFQ2, 2026-12-26)

Copy of `walkQ`/`loopQ` of `WLeafQ.lean` parameterised by the witness reader `rd` (so that the soundness proof only uses the
specification of the reader); cut rule 11 is not supported (rejected).  Definitions only.
-/

namespace Delta5.N7acc.Q
open Delta5.N7acc

/-- leaf: certificates for the facets that were not cut (structural form of `leafQ`) -/
def leafAux2 (p : Par) (T FT cm : ℕ) : ℕ → ℕ → List ℕ → Option (List ℕ)
  | 0, _, ts => some ts
  | n + 1, i, ts =>
    if Nat.beq (Nat.mod (Nat.shiftRight cm i) 2) 1 then leafAux2 p T FT cm n (Nat.succ i) ts
    else match ts with
      | [] => none
      | F :: ts' => if fkQ p T (Nat.mod (facetQ p FT i) p.XL) F then leafAux2 p T FT cm n (Nat.succ i) ts' else none

lemma leafQ_eq (p : Par) (T FT cm : ℕ) : ∀ (n i : ℕ) (ts : List ℕ),
    (Nat.rec (motive := fun _ => ℕ → List ℕ → Option (List ℕ)) (fun _ ts => some ts)
    (fun _ ih i ts =>
      if Nat.beq (Nat.mod (Nat.shiftRight cm i) 2) 1 then ih (Nat.succ i) ts
      else match ts with
        | [] => none
        | F :: ts' => if fkQ p T (Nat.mod (facetQ p FT i) p.XL) F then ih (Nat.succ i) ts' else none) n : ℕ → List ℕ → Option (List ℕ)) i ts
    = leafAux2 p T FT cm n i ts := by
  intro n
  induction n with
  | zero => intro i ts; rfl
  | succ n ih =>
    intro i ts
    simp only [leafAux2]
    show (if Nat.beq (Nat.mod (Nat.shiftRight cm i) 2) 1 then _ else _) = _
    split_ifs with h
    · exact ih _ _
    · cases ts with
      | nil => rfl
      | cons F ts' => simp only []; split_ifs <;> first | rfl | exact ih _ _

lemma leafQ_eq' (p : Par) (T FT cm nfs : ℕ) (ts : List ℕ) : leafQ p T FT cm nfs ts = leafAux2 p T FT cm nfs 0 ts :=
  leafQ_eq p T FT cm nfs 0 ts

mutual
def walkQ2 (rd : List ℕ → Option (ℕ × ℕ × List ℕ)) (p : Par) : ℕ → List ℕ → ℕ → Option (List ℕ)
  | 0, _, _ => none
  | _ + 1, [], _ => none
  | fuel + 1, t :: ts, T =>
    if t = 4 then
      match ts with
      | _ :: ts' => some ts'
      | [] => none
    else if t = 1 then
      match rd ts with
      | none => none
      | some (FT, nfs, ts') => loopQ2 rd p fuel FT nfs T 0 none ts'
    else none

def loopQ2 (rd : List ℕ → Option (ℕ × ℕ × List ℕ)) (p : Par) : ℕ → ℕ → ℕ → ℕ → ℕ → Option (ℕ × ℕ) → List ℕ → Option (List ℕ)
  | 0, _, _, _, _, _, _ => none
  | _ + 1, _, _, _, _, _, [] => none
  | fuel + 1, FT, nfs, T, cm, last, t :: ts =>
    if t = 2 then
      match ts with
      | idx :: ts' =>
        if Nat.blt idx nfs then
          let f := facetQ p FT idx
          let nf := negRowQ p f
          if rowOKQ p f && rowOKQ p nf then
            match walkQ2 rd p fuel ts' (cutRow p T nf) with
            | none => none
            | some ts'' => loopQ2 rd p fuel FT nfs (cutRow p T f) (Nat.lor cm (Nat.shiftLeft 1 idx)) (some (T, f)) ts''
          else none
        else none
      | [] => none
    else if t = 5 then
      match ts with
      | idx :: F :: ts' =>
        if Nat.blt idx nfs then
          let f := facetQ p FT idx
          if rowOKQ p f && fkQ p T (Nat.mod f p.XL) F then
            loopQ2 rd p fuel FT nfs (cutRow p T f) (Nat.lor cm (Nat.shiftLeft 1 idx)) (some (T, f)) ts'
          else none
        else none
      | _ => none
    else if t = 3 then
      match ts with
      | flag :: ts' =>
        if flag = 0 then leafQ p T FT cm nfs ts'
        else if flag = 1 then
          match last, ts' with
          | some (Tb, l), F :: ts'' => if fkQ p Tb (Nat.sub p.b2ones (Nat.mod l p.XL)) F then some ts'' else none
          | _, _ => none
        else if flag = 2 then walkQ2 rd p fuel ts' T
        else none
      | [] => none
    else none
end

def runChunkQ2 (rd : List ℕ → Option (ℕ × ℕ × List ℕ)) (p : Par) (fuel : ℕ) (toks : List ℕ) (T0 n0 : ℕ) : Bool :=
  tableOKQ p T0 n0 &&
  match walkQ2 rd p fuel toks T0 with
  | some [] => true
  | _ => false

end Delta5.N7acc.Q
