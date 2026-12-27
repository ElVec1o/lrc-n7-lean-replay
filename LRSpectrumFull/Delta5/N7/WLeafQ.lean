import Mathlib
import LRSpectrumFull.Delta5.N7.WLeaf

/-!
# N7.WLeafQ: "fact-per-Nat" walker (LEAN_WLEAFP3, 2026-12-26)

One Farkas fact = ONE natural number `F` (header fields, slack lanes `N`, sparse multiplier pairs), the cell is ONE natural
number `T` (row `i` at bit offset `RS * i`, lanes of `W` bits, an extra lane equal to 1).  Every kernel step is a `Nat` primitive
(`Nat.add/sub/mul/mod/div/shiftLeft/shiftRight/land/beq/ble`, GMP-backed); recursion is by `Nat.rec` / `List.rec` directly
(no `brecOn`), constants are hoisted into a parameter record `Par`.

Check of one fact `F` against the cell `T` and the target row `G` (lane `l` of a packed row holds `coefficient + 2^BE`):
  `d`, pairs `(i_k, m_k)`, slack `N` (lanes `n_l >= 0`); `q = sum_k m_k (T >> RS i_k)`, `Qt = q mod 2^(W L)`, `s = lane L of q = sum m_k`;
  `V = d G + (2^BE s + 2^(W-1) - 2^BE d) * ones + N - Qt - sigma`, `sigma = N mod (2^W - 1) = sum n_l`;
  lane `l` of `V` is `e_l + 2^(W-1) + n_l` (lane 0: minus `sigma`), `e = d g - sum m_k r_{i_k}`;
  accept iff all lanes of `V` have bit `W-1` set, i.e. `e_l + n_l >= 0` and `e_0 >= sum_{l>=1} n_l` (n_0 is free).
This is the Farkas condition of `fkOK` (`e_0 + sum min(e_l,0) >= 0`).

STATUS: prototype for the gate measurement; soundness of `fkQ` is in `WLeafQS.lean`; the builder is tested against
`Wit.fs` by kernel evaluation on sample witnesses (not proved).
-/

namespace Delta5.N7acc.Q

structure Par where
  W : ℕ
  L : ℕ
  BE : ℕ
  MB : ℕ
  IB : ℕ
  B : ℕ
  WL : ℕ
  XL : ℕ
  RS : ℕ
  X : ℕ
  ones : ℕ
  beta : ℕ
  bones : ℕ
  b2ones : ℕ
  hiG : ℕ
  hiN : ℕ
  Hh : ℕ
  Hones : ℕ
  Bm1 : ℕ
  DM : ℕ
  PB : ℕ
  PM : ℕ
  IM : ℕ
  emp : ℕ

def mkPar (W L BE MB IB : ℕ) : Par :=
  let B := 2 ^ W
  let XL := 2 ^ (W * L)
  let ones := (XL - 1) / (B - 1)
  let beta := 2 ^ BE
  { W := W, L := L, BE := BE, MB := MB, IB := IB, B := B, WL := W * L, XL := XL, RS := W * (L + 1),
    X := 2 ^ (W * (L + 1)), ones := ones, beta := beta, bones := beta * ones, b2ones := 2 * beta * ones,
    hiG := ones * (B - 2 ^ (BE + 1)), hiN := ones * (B - 2 ^ (W - 6)), Hh := 2 ^ (W - 1),
    Hones := 2 ^ (W - 1) * ones, Bm1 := B - 1, DM := 2 ^ MB, PB := IB + MB, PM := 2 ^ (IB + MB), IM := 2 ^ IB,
    emp := beta * ones - 1 }

/-- parameter conditions (checked once per chunk) -/
def parOK (p : Par) : Bool :=
  decide (16 ≤ p.W) && decide (1 ≤ p.L) && decide (p.L ≤ 16) && decide (p.MB + p.BE + 16 ≤ p.W) &&
    decide (p.BE + 18 ≤ p.W) && decide (1 ≤ p.IB) && decide (p.IB + p.MB + 8 + p.WL ≤ 2 ^ 20)

/-! ### the fact check -/

/-- `q = Σ_k m_k (T >> sh_k)` over `nn` pairs packed in `F` (pair = `i + 2^IB m`, `PB` bits) -/
def pairLoopQ (p : Par) (T : ℕ) (nn F : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun _ q => q)
    (fun _ ih F q =>
      ih (Nat.shiftRight F p.PB)
        (Nat.add q (Nat.mul (Nat.shiftRight (Nat.mod F p.PM) p.IB)
          (Nat.mod (Nat.shiftRight T (Nat.mul (Nat.mod (Nat.mod F p.PM) p.IM) p.RS)) p.X)))) nn F 0

/-- check of one fact `F` on the cell `T` for the target `G` (L lanes, biased) -/
def fkQ (p : Par) (T G F : ℕ) : Bool :=
  let c := Nat.mod F 4
  let F1 := Nat.shiftRight F 2
  let d := Nat.mod F1 p.DM
  let F2 := Nat.shiftRight F1 p.MB
  let nn := Nat.mod F2 256
  let F3 := Nat.shiftRight F2 8
  let N := Nat.mod F3 p.XL
  let F4 := Nat.shiftRight F3 p.WL
  let q := pairLoopQ p T nn F4
  let Qt := Nat.mod q p.XL
  let s := Nat.mod (Nat.shiftRight q p.WL) p.B
  let sg := Nat.mod N p.Bm1
  let G' := if c = 1 then G else p.emp
  let cc := Nat.sub (Nat.add (Nat.mul p.beta s) p.Hh) (Nat.mul p.beta d)
  let V := Nat.sub (Nat.sub (Nat.add (Nat.add (Nat.mul d G') (Nat.mul cc p.ones)) N) Qt) sg
  (Nat.beq c 1 || Nat.beq c 2) && Nat.blt 0 d && Nat.blt G' p.XL && Nat.beq (Nat.land G' p.hiG) 0 &&
    Nat.beq (Nat.land N p.hiN) 0 && Nat.ble (Nat.mul p.beta d) (Nat.add (Nat.mul p.beta s) p.Hh) &&
    Nat.beq (Nat.land V p.Hones) p.Hones && Nat.blt V p.XL


/-! ### rows, tables, facets -/

/-- biased packing of an integer row (lanes of `W` bits, lane `l` = `a_l + 2^BE`, rows shorter than `L` read as 0) -/
def packQ (p : Par) (r : List ℤ) : ℕ :=
  (List.range p.L).foldr (fun l acc => Nat.add (Nat.shiftLeft acc p.W) (Int.toNat (r.getD l 0 + (p.beta : ℤ)))) 0

/-- the table row: biased lanes plus the extra lane `1` -/
def rowNatQ (p : Par) (r : List ℤ) : ℕ := Nat.add (packQ p r) p.XL

/-- lane bound of a biased row (all lanes `< 2^(BE+1)`), the extra lane is cut off -/
def rowOKQ (p : Par) (f : ℕ) : Bool := Nat.beq (Nat.land (Nat.mod f p.XL) p.hiG) 0

/-- cell table: the NEWEST row is at the bottom (bits `[0, RS)`), `T' = T 2^RS + row` -/
def tableOfQ (p : Par) (rows : List (List ℤ)) : ℕ :=
  rows.foldl (fun T r => Nat.add (Nat.shiftLeft T p.RS) (rowNatQ p r)) 0

def rowsOKQ (p : Par) (rows : List (List ℤ)) : Bool :=
  rows.all fun r => rowOKQ p (packQ p r) && Nat.beq r.length p.L

def unitQ (p : Par) (t : ℕ) : ℕ := Nat.pow 2 (Nat.mul p.W t)

/-- add `c * u` to a biased vector (the result stays a natural number: biased lanes absorb the sign) -/
def addI (acc : ℕ) (c : ℤ) (u : ℕ) : ℕ :=
  match c with
  | Int.ofNat a => Nat.add acc (Nat.mul a u)
  | Int.negSucc a => Nat.sub acc (Nat.mul (Nat.succ a) u)

def negRowQ (p : Par) (f : ℕ) : ℕ := Nat.add (Nat.sub p.b2ones (Nat.mod f p.XL)) p.XL

/-- row `i` of the facet table -/
def facetQ (p : Par) (FT i : ℕ) : ℕ := Nat.mod (Nat.shiftRight FT (Nat.mul p.RS i)) p.X

/-- pair facets `ups2_b - lows_a` (diagonal skipped when `jz`), appended to the facet table -/
def pairsQ (p : Par) (jz : Bool) (U2 : List ℕ) (lows : List ℕ) (acc : ℕ × ℕ) : ℕ × ℕ :=
  (List.rec (motive := fun _ => ℕ → ℕ × ℕ → ℕ × ℕ) (fun _ acc => acc)
    (fun la _ ih ia acc =>
      ih (Nat.succ ia)
        ((List.rec (motive := fun _ => ℕ → ℕ × ℕ → ℕ × ℕ) (fun _ acc => acc)
          (fun ub _ ih2 ib acc =>
            ih2 (Nat.succ ib)
              (if jz && Nat.beq ia ib then acc
               else (Nat.add acc.1 (Nat.shiftLeft (Nat.add (Nat.sub ub la) p.XL) (Nat.mul p.RS acc.2)), Nat.succ acc.2))) U2) 0 acc))
    lows) 0 acc

/-- lower form of the `t`-th transported runner (biased), token `u` = zigzag `m` (sc, jj = sc * j positive, checked by `hdrOKQ`) -/
def lowQ (H : Hdr) (p : Par) (sc jj t u : ℕ) : ℕ :=
  let a := Nat.shiftRight (Nat.succ u) 1
  let rho := unitQ p (rhoI (t + 2))
  let v := if Nat.beq (Nat.mod u 2) 1 then Nat.sub p.bones (Nat.mul (Nat.sub (Nat.mul sc a) 1) rho)
           else Nat.add p.bones (Nat.mul (Nat.succ (Nat.mul sc a)) rho)
  if H.unit then v else Nat.sub v (Nat.mul jj (unitQ p (yvI H.n (t + 2))))

def upQ (H : Hdr) (p : Par) (sc jj t u : ℕ) : ℕ :=
  let a := Nat.shiftRight (Nat.succ u) 1
  let rho := unitQ p (rhoI (t + 2))
  let v := if Nat.beq (Nat.mod u 2) 1 then Nat.sub p.bones (Nat.mul (Nat.succ (Nat.mul sc (Nat.sub a 1))) rho)
           else Nat.add p.bones (Nat.mul (Nat.sub (Nat.add (Nat.mul sc a) sc) 1) rho)
  if H.unit then v else Nat.sub v (Nat.mul jj (unitQ p (yvI H.n (t + 2))))

/-- sanity of the header assumed by the Nat-only builder (checked once) -/
def hdrOKQ (H : Hdr) : Bool :=
  decide (0 < H.sc) && decide (2 ≤ H.sc) && H.wins.all fun w => decide (0 < w.1) && decide (0 ≤ w.2.1) && decide (0 ≤ w.2.2)

/-- kind-0 witness: facet table `FT` (val facets, then the pair facets) and its length -/
def k0Q (H : Hdr) (p : Par) (bid k w : ℕ) (ms : List ℕ) : Option (ℕ × ℕ) :=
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
    let lows := Nat.add p.bones (Nat.mul a8.toNat (unitQ p 0)) ::
      (List.rec (motive := fun _ => ℕ → List ℕ) (fun _ => []) (fun u _ ih t => lowQ H p sc jj t u :: ih (Nat.succ t)) ms 0)
    let U2 := Nat.sub (Nat.add (Nat.add p.bones (Nat.mul b8.toNat (unitQ p 0))) p.bones) jf ::
      (List.rec (motive := fun _ => ℕ → List ℕ) (fun _ => []) (fun u _ ih t => Nat.sub (Nat.add (upQ H p sc jj t u) p.bones) jf :: ih (Nat.succ t)) ms 0)
    some (pairsQ p (Nat.beq jf 0) U2 lows (jv.2.1, jv.2.2))

/-! ### witness reader (packed) -/

def readWitQ (H : Hdr) (p : Par) : List ℕ → Option (ℕ × ℕ × List ℕ)
  | [] => none
  | kind :: ts =>
    if kind = 0 then
      match ts with
      | bid :: k :: w :: ts' =>
        match readNats k ts' with
        | none => none
        | some (ms, ts'') =>
          match k0Q H p bid k w ms with
          | none => none
          | some (FT, nf) => some (FT, nf, ts'')
      | _ => none
    else if kind = 2 then
      match readWit H (kind :: ts) with
      | none => none
      | some (wt, ts') =>
        let fs := wt.fs H.nv
        let r := fs.foldl (fun (acc : ℕ × ℕ) f => (Nat.add acc.1 (Nat.shiftLeft (rowNatQ p f) (Nat.mul p.RS acc.2)), Nat.succ acc.2)) (0, 0)
        some (r.1, r.2, ts')
    else none

/-! ### the walker -/

/-- leaf: certificates for the facets that were not cut -/
def leafQ (p : Par) (T FT cm nfs : ℕ) (ts : List ℕ) : Option (List ℕ) :=
  Nat.rec (motive := fun _ => ℕ → List ℕ → Option (List ℕ)) (fun _ ts => some ts)
    (fun _ ih i ts =>
      if Nat.beq (Nat.mod (Nat.shiftRight cm i) 2) 1 then ih (Nat.succ i) ts
      else match ts with
        | [] => none
        | F :: ts' => if fkQ p T (Nat.mod (facetQ p FT i) p.XL) F then ih (Nat.succ i) ts' else none) nfs 0 ts

def cutRow (p : Par) (T r : ℕ) : ℕ := Nat.add (Nat.shiftLeft T p.RS) r

mutual
def walkQ (H : Hdr) (p : Par) : ℕ → List ℕ → ℕ → Option (List ℕ)
  | 0, _, _ => none
  | _ + 1, [], _ => none
  | fuel + 1, t :: ts, T =>
    if t = 4 then
      match ts with
      | _ :: ts' => some ts'
      | [] => none
    else if t = 1 then
      match readWitQ H p ts with
      | none => none
      | some (FT, nfs, ts') => loopQ H p fuel FT nfs T 0 none ts'
    else none

def loopQ (H : Hdr) (p : Par) : ℕ → ℕ → ℕ → ℕ → ℕ → Option (ℕ × ℕ) → List ℕ → Option (List ℕ)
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
            match walkQ H p fuel ts' (cutRow p T nf) with
            | none => none
            | some ts'' => loopQ H p fuel FT nfs (cutRow p T f) (Nat.lor cm (Nat.shiftLeft 1 idx)) (some (T, f)) ts''
          else none
        else none
      | [] => none
    else if t = 11 then
      match ts with
      | idx :: e :: ts' =>
        if Nat.blt idx nfs then
          let f0 := Nat.mod (facetQ p FT idx) p.XL
          let big := Nat.mul 65536 f0
          let sub := Nat.add (Nat.mul 65535 p.bones) e
          if Nat.ble sub big then
            let f := Nat.add (Nat.sub big sub) p.XL
            let nf := negRowQ p f
            if rowOKQ p f && rowOKQ p nf then
              match walkQ H p fuel ts' (cutRow p T nf) with
              | none => none
              | some ts'' => loopQ H p fuel FT nfs (cutRow p T f) (Nat.lor cm (Nat.shiftLeft 1 idx)) (some (T, f)) ts''
            else none
          else none
        else none
      | _ => none
    else if t = 5 then
      match ts with
      | idx :: F :: ts' =>
        if Nat.blt idx nfs then
          let f := facetQ p FT idx
          if rowOKQ p f && fkQ p T (Nat.mod f p.XL) F then
            loopQ H p fuel FT nfs (cutRow p T f) (Nat.lor cm (Nat.shiftLeft 1 idx)) (some (T, f)) ts'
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
        else if flag = 2 then walkQ H p fuel ts' T
        else none
      | [] => none
    else none
end

/-- the start table is well formed: `n` rows, lanes bounded, extra lane exactly 1 -/
def tableOKQ (p : Par) (T n : ℕ) : Bool :=
  let ones := Nat.div (Nat.sub (Nat.pow p.X n) 1) (Nat.sub p.X 1)
  parOK p && Nat.blt T (Nat.pow p.X n) &&
    Nat.beq (Nat.land T (Nat.mul ones p.hiG)) 0 &&
    Nat.beq (Nat.land T (Nat.mul ones (Nat.mul (Nat.sub p.B 2) p.XL))) 0 &&
    Nat.beq (Nat.land T (Nat.mul ones p.XL)) (Nat.mul ones p.XL)

def runChunkQ (H : Hdr) (p : Par) (fuel : ℕ) (toks : List ℕ) (T0 n0 : ℕ) : Bool :=
  hdrOKQ H && tableOKQ p T0 n0 &&
  match walkQ H p fuel toks T0 with
  | some [] => true
  | _ => false

end Delta5.N7acc.Q
