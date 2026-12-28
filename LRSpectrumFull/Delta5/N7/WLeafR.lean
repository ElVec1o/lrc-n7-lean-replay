import Mathlib
import LRSpectrumFull.Delta5.N7.WLeafQ3C

/-!
# N7.WLeafR: the lemma-leaf walker (K7_GATE, 2026-12-26)

Definitions only (soundness: `WLeafRS.lean`).  Extension of the walker `walkQ2`/`loopQ2` of `WLeafQ2L.lean` by

* a lemma stack `K` (a natural number, row `i` at bit offset `RS * i`, newest row at slot 0, same layout as the cell table `T`);
* token `6 H` (lemma): `H = nonce + 2^32 (G + 2^(W L) F)`; `fkQ p T G F` with `c = 1` proves `G >= 0` on the current cell, `G`
  is pushed on `K`.  `K` is a parameter of the walkers, so it is cut back automatically when a child subtree returns;
* leaf flag 4: every facet not cut is the sum of three lemma rows (slot numbers, 16 bits each, slot 0 = the zero row);
* leaf flag 5: the cell is empty (`fkQ` with `c = 2`).
Mathlib + WLeafQ3C only.
-/

namespace Delta5.N7acc.Q
open Delta5.N7acc

/-- row of slot `s`: `s = 0` the zero row (biased lanes `2^BE`, extra lane 1), else `K[s-1]` -/
def rowK (p : Par) (K s : ℕ) : ℕ :=
  if Nat.beq s 0 = true then Nat.add p.bones p.XL
  else Nat.mod (Nat.shiftRight K (Nat.mul p.RS (Nat.pred s))) p.X

/-- the lemma step: token `H` -/
def lemR (p : Par) (T K H : ℕ) : Option ℕ :=
  let H1 := Nat.shiftRight H 32
  let G := Nat.mod H1 p.XL
  let F := Nat.shiftRight H1 p.WL
  if (Nat.beq (Nat.mod F 4) 1 && fkQ p T G F) = true then some (Nat.add (Nat.shiftLeft K p.RS) (Nat.add G p.XL)) else none

/-- lemma leaf: facet `i` (not cut) = sum of the three slot rows -/
def leafRAux (p : Par) (K FT cm : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | n + 1, i, sl =>
    if Nat.beq (Nat.mod (Nat.shiftRight cm i) 2) 1 then leafRAux p K FT cm n (Nat.succ i) sl
    else
      let r1 := rowK p K (Nat.mod sl 65536)
      let r2 := rowK p K (Nat.mod (Nat.shiftRight sl 16) 65536)
      let r3 := rowK p K (Nat.mod (Nat.shiftRight sl 32) 65536)
      if (Nat.ble p.XL r1 && Nat.ble p.XL r2 && Nat.ble p.XL r3 &&
          Nat.beq (Nat.add (Nat.add r1 r2) r3) (Nat.add (facetQ p FT i) (Nat.mul 2 (Nat.add p.bones p.XL)))) = true
      then leafRAux p K FT cm n (Nat.succ i) (Nat.shiftRight sl 48)
      else false

mutual
def walkR (rd : List ℕ → Option (ℕ × ℕ × List ℕ)) (p : Par) : ℕ → List ℕ → ℕ → ℕ → Option (List ℕ)
  | 0, _, _, _ => none
  | _ + 1, [], _, _ => none
  | fuel + 1, t :: ts, T, K =>
    if t = 6 then
      match ts with
      | H :: ts' =>
        match lemR p T K H with
        | none => none
        | some K' => walkR rd p fuel ts' T K'
      | [] => none
    else if t = 4 then
      match ts with
      | _ :: ts' => some ts'
      | [] => none
    else if t = 1 then
      match rd ts with
      | none => none
      | some (FT, nfs, ts') => loopR rd p fuel FT nfs T K 0 none ts'
    else none

def loopR (rd : List ℕ → Option (ℕ × ℕ × List ℕ)) (p : Par) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Option (ℕ × ℕ) → List ℕ → Option (List ℕ)
  | 0, _, _, _, _, _, _, _ => none
  | _ + 1, _, _, _, _, _, _, [] => none
  | fuel + 1, FT, nfs, T, K, cm, last, t :: ts =>
    if t = 6 then
      match ts with
      | H :: ts' =>
        match lemR p T K H with
        | none => none
        | some K' => loopR rd p fuel FT nfs T K' cm last ts'
      | [] => none
    else if t = 2 then
      match ts with
      | idx :: ts' =>
        if Nat.blt idx nfs then
          let f := facetQ p FT idx
          let nf := negRowQ p f
          if rowOKQ p f && rowOKQ p nf then
            match walkR rd p fuel ts' (cutRow p T nf) K with
            | none => none
            | some ts'' => loopR rd p fuel FT nfs (cutRow p T f) K (Nat.lor cm (Nat.shiftLeft 1 idx)) (some (T, f)) ts''
          else none
        else none
      | [] => none
    else if t = 5 then
      match ts with
      | idx :: F :: ts' =>
        if Nat.blt idx nfs then
          let f := facetQ p FT idx
          if rowOKQ p f && fkQ p T (Nat.mod f p.XL) F then
            loopR rd p fuel FT nfs (cutRow p T f) K (Nat.lor cm (Nat.shiftLeft 1 idx)) (some (T, f)) ts'
          else none
        else none
      | _ => none
    else if t = 3 then
      match ts with
      | flag :: ts' =>
        if flag = 0 then leafQ p T FT cm nfs ts'
        else if flag = 4 then
          match ts' with
          | SL :: ts'' => if leafRAux p K FT cm nfs 0 (Nat.shiftRight SL 32) then some ts'' else none
          | [] => none
        else if flag = 5 then
          match ts' with
          | F :: ts'' => if (Nat.beq (Nat.mod F 4) 2 && fkQ p T 0 F) = true then some ts'' else none
          | [] => none
        else if flag = 1 then
          match last, ts' with
          | some (Tb, l), F :: ts'' => if fkQ p Tb (Nat.sub p.b2ones (Nat.mod l p.XL)) F then some ts'' else none
          | _, _ => none
        else if flag = 2 then walkR rd p fuel ts' T K
        else none
      | [] => none
    else none
end

def runChunkR (rd : List ℕ → Option (ℕ × ℕ × List ℕ)) (p : Par) (fuel : ℕ) (toks : List ℕ) (T0 n0 : ℕ) : Bool :=
  tableOKQ p T0 n0 &&
  match walkR rd p fuel toks T0 0 with
  | some [] => true
  | _ => false

/-- the executable checker with the fast hybrid reader -/
def runChunkR4 (H : Hdr) (p : Par) (fuel : ℕ) (toks : List ℕ) (T0 n0 : ℕ) : Bool :=
  runChunkR (readWitQ3 H p) p fuel toks T0 n0

/-- kind-0 witness: facet table `FT` (val facets, then the pair facets) and its length -/
def k0R (H : Hdr) (p : Par) (bid k w : ℕ) (ms : List ℕ) : Option (ℕ × ℕ) :=
  match H.wins[w]? with
  | none => none
  | some (j, a8, b8) =>
    let cnt := H.n - 1 - k
    let sc := H.sc.toNat
    let jj := Nat.mul sc j.toNat
    -- (jf, val facet table, number of val facets)
    let jv : ℕ × ℕ × ℕ :=
      if 0 < bid then
        let jf := Nat.rec (motive := fun _ => ℕ) 0
          (fun q acc => Nat.add acc (Nat.mul (Nat.mul 2 (Nat.mod (Nat.div bid (Nat.pow 4 q)) 4)) (unitQ p (rhoI (k + 2 + q))))) cnt
        let r := Nat.rec (motive := fun _ => ℕ) 0
          (fun q acc =>
            Nat.add acc (Nat.shiftLeft
              (Nat.add (Nat.sub (Nat.add p.bones (Nat.mul (Nat.mul sc (Nat.mod (Nat.div bid (Nat.pow 4 q)) 4)) (unitQ p (rhoI (k + 2 + q))))) jf) p.XL)
              (Nat.mul p.RS q))) cnt
        (jf, r, cnt)
      else
        Nat.rec (motive := fun _ => ℕ × ℕ × ℕ) (0, 0, 0)
          (fun s st =>
            let e := unitQ p (rhoI (H.n - s))
            let l := st.1
            let l' := Nat.add (Nat.mul 2 l) (Nat.mul 2 e)
            if Nat.beq s 0 then (l', 0, 0)
            else (l', Nat.add st.2.1 (Nat.shiftLeft (Nat.add (Nat.sub (Nat.add p.bones (Nat.mul (Nat.sub sc 2) e)) l) p.XL) (Nat.mul p.RS st.2.2)),
              Nat.succ st.2.2)) cnt
    let jf := jv.1
    let lows := addI p.bones a8 (unitQ p 0) ::
      (List.rec (motive := fun _ => ℕ → List ℕ) (fun _ => []) (fun u _ ih t => lowQ H p sc jj t u :: ih (Nat.succ t)) ms 0)
    let U2 := Nat.sub (Nat.add (addI p.bones b8 (unitQ p 0)) p.bones) jf ::
      (List.rec (motive := fun _ => ℕ → List ℕ) (fun _ => []) (fun u _ ih t => Nat.sub (Nat.add (upQ H p sc jj t u) p.bones) jf :: ih (Nat.succ t)) ms 0)
    some (pairsQ p (Nat.beq jf 0) U2 lows (jv.2.1, jv.2.2))


/-- the header sanity check without the sign conditions on the window constants (they are signed in the phase frame) -/
def hdrOKR (H : Hdr) : Bool :=
  decide (0 < H.sc) && decide (2 ≤ H.sc) && H.wins.all fun w => decide (0 < w.1)

/-- measurement reader for kind 0 only (signed window constants) -/
def readWitR (H : Hdr) (p : Par) : List ℕ → Option (ℕ × ℕ × List ℕ)
  | [] => none
  | kind :: ts =>
    if kind = 0 then
      match ts with
      | bid :: k :: w :: ts' =>
        match readNats k ts' with
        | none => none
        | some (ms, ts'') =>
          match k0R H p bid k w ms with
          | none => none
          | some (FT, nf) => some (FT, nf, ts'')
      | _ => none
    else none

/-- measurement variant: the unproved packed witness builder `readWitR` (k0Q of WLeafQ.lean with signed window constants) in place of the verified hybrid reader -/
def runChunkR5 (H : Hdr) (p : Par) (fuel : ℕ) (toks : List ℕ) (T0 n0 : ℕ) : Bool :=
  hdrOKR H && runChunkR (readWitR H p) p fuel toks T0 n0

end Delta5.N7acc.Q
