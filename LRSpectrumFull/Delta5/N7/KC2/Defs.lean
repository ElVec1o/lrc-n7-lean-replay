/-! KC2 prototype v0 (FABLE_KC2, 2027-01-02): a kernel-economical chunk checker for RD-type certificates.
Init-only, definitions only, NO soundness proof here (the proof plan is in REPORT.md).  Design rules, from the micro-benchmarks:
raw recursors only (`List.rec`, `Nat.rec`, `Bool.rec`), no `if`/`match`/`Option`/`Prod`/`&&`, continuation-passing loops,
every check folded into one `bad : Nat` accumulator (0 = accept), constants as projections of one record.
Every token carries a 32-bit nonce (bits 3..34): without it the lazily built state terms collide in the kernel's 32-bit expression hash
(a Nat literal is hashed by its low 64 bits, and rows mostly share them) and cache lookups degenerate into deep structural compares. -/
namespace KC2
noncomputable section

structure Par where
  W : Nat
  RS : Nat
  X : Nat
  Xm1 : Nat
  XL : Nat
  WL : Nat
  B : Nat
  beta : Nat
  ones : Nat
  b2ones : Nat
  hiG : Nat
  hiN : Nat
  Hh : Nat
  Hones : Nat
  Bm1 : Nat
  DM : Nat
  PB : Nat
  PM : Nat
  IB : Nat
  IM : Nat
  Z : Nat
  Z2 : Nat
  S0 : Nat
  S1 : Nat
  S2 : Nat
  S3 : Nat
  n : Nat
  n1 : Nat
  sc : Nat
  scm2 : Nat
  c2sc1 : Nat
  bp1 : Nat
  QLIM : Nat
  NW : Nat
  WJ : Nat
  WA : Nat
  WB : Nat

def mkPar (W L BE MB IB n sc NW WJ WA WB : Nat) : Par :=
  let B := 2 ^ W
  let XL := 2 ^ (W * L)
  let ones := (XL - 1) / (B - 1)
  let beta := 2 ^ BE
  { W := W, RS := W * (L + 1), X := 2 ^ (W * (L + 1)), Xm1 := 2 ^ (W * (L + 1)) - 1, XL := XL, WL := W * L, B := B, beta := beta, ones := ones,
    b2ones := 2 * beta * ones, hiG := ones * (B - 2 ^ (BE + 1)), hiN := ones * (B - 2 ^ (W - 6)), Hh := 2 ^ (W - 1),
    Hones := 2 ^ (W - 1) * ones, Bm1 := B - 1, DM := 2 ^ MB, PB := IB + MB, PM := 2 ^ (IB + MB), IB := IB, IM := 2 ^ IB,
    Z := beta * ones + XL, Z2 := 2 * (beta * ones + XL), S0 := 35 + W * L, S1 := 2 + MB, S2 := 2 + MB + 8 + W * L, S3 := 2 + MB + 8,
    n := n, n1 := n - 1, sc := sc, scm2 := sc - 2, c2sc1 := 2 * sc + 1, bp1 := beta + 1, QLIM := (beta - 1) / 4,
    NW := NW, WJ := WJ, WA := WA, WB := WB }

local macro "DIG(" p:term "," t:term "," i:term ")" : term =>
  `(Nat.mod (Nat.shiftRight $t (Nat.mul (Par.RS $p) $i)) (Par.X $p))
local macro "DIGK(" p:term "," t:term "," i:term ")" : term =>
  `(Nat.shiftRight (Nat.land $t (Nat.shiftLeft (Par.Xm1 $p) (Nat.mul (Par.RS $p) $i))) (Nat.mul (Par.RS $p) $i))
local macro "FLD(" s:term "," i:term ")" : term => `(Nat.mod (Nat.shiftRight $s (Nat.mul 16 $i)) 65536)

/-! ### Farkas check (same arithmetic and the same fact format `F` as `fkQ`, lemma case `c = 1`) -/
def fkFin (p : Par) (G F d N q : Nat) : Nat :=
  (fun V : Nat =>
    Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor
      (Nat.land G p.hiG) (Nat.land N p.hiN))
      (Nat.xor (Nat.land V p.Hones) p.Hones))
      (Nat.shiftRight V p.WL))
      (Nat.sub (Nat.mul p.beta d) (Nat.add (Nat.mul p.beta (Nat.mod (Nat.shiftRight q p.WL) p.B)) p.Hh)))
      (Nat.sub 1 d))
      (Nat.xor (Nat.mod F 4) 1))
  (Nat.sub (Nat.sub (Nat.add (Nat.add (Nat.mul d G)
    (Nat.mul (Nat.sub (Nat.add (Nat.mul p.beta (Nat.mod (Nat.shiftRight q p.WL) p.B)) p.Hh) (Nat.mul p.beta d)) p.ones)) N)
    (Nat.mod q p.XL)) (Nat.mod N p.Bm1))

def fkBad (p : Par) (T G F : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat)
    (fun _ q => fkFin p G F (Nat.mod (Nat.shiftRight F 2) p.DM) (Nat.mod (Nat.shiftRight F p.S3) p.XL) q)
    (fun _ ih Fp q =>
      ih (Nat.shiftRight Fp p.PB)
        (Nat.add q (Nat.mul (Nat.shiftRight (Nat.mod Fp p.PM) p.IB)
          (Nat.shiftRight (Nat.land T (Nat.shiftLeft p.Xm1 (Nat.mul (Nat.mod (Nat.mod Fp p.PM) p.IM) p.RS))) (Nat.mul (Nat.mod (Nat.mod Fp p.PM) p.IM) p.RS)))))
    (Nat.mod (Nat.shiftRight F p.S1) 256) (Nat.shiftRight F p.S2) 0

/-! ### the leaf: witness rows on demand, dominance identities, validity identities -/
def loopV (p : Par) (K VT nval CUR bad : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat) (fun _ bad => bad)
    (fun i ih CUR bad => ih (Nat.shiftRight CUR 48)
      (Nat.lor bad (Nat.xor
        (Nat.add (Nat.add DIGK(p, K, Nat.mod CUR 65536) DIGK(p, K, FLD(CUR, 1))) DIGK(p, K, FLD(CUR, 2)))
        (Nat.add DIG(p, VT, i) p.Z2))))
    nval CUR bad

def loopC (p : Par) (K WT VT AS BS m nB nval cnt CUR bad : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat) (fun CUR bad => loopV p K VT nval CUR bad)
    (fun q ih CUR bad => ih (Nat.shiftRight CUR 16)
      (Nat.lor bad (Nat.lor
        (Nat.lor (Nat.sub (Nat.succ FLD(AS, Nat.div q nB)) m) (Nat.sub (Nat.succ FLD(BS, Nat.mod q nB)) m))
        (Nat.xor (Nat.add DIGK(p, K, Nat.mod CUR 65536) DIG(p, WT, FLD(AS, Nat.div q nB)))
                 (Nat.add DIG(p, WT, Nat.add m FLD(BS, Nat.mod q nB)) p.Z)))))
    cnt CUR bad

def loopB (p : Par) (K WT VT AS BS m nA nB nval CUR bad : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat) (fun CUR bad => loopC p K WT VT AS BS m nB nval (Nat.mul nA nB) CUR bad)
    (fun b ih CUR bad => ih (Nat.shiftRight CUR 32)
      (Nat.lor bad (Nat.lor (Nat.sub (Nat.succ (Nat.mod CUR 65536)) nB)
        (Nat.xor (Nat.add DIGK(p, K, FLD(CUR, 1)) DIG(p, WT, Nat.add m FLD(BS, Nat.mod CUR 65536)))
                 (Nat.add DIG(p, WT, Nat.add m b) p.Z)))))
    m CUR bad

def loopA (p : Par) (K WT VT AS BS m nA nB nval CUR bad : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat) (fun CUR bad => loopB p K WT VT AS BS m nA nB nval CUR bad)
    (fun a ih CUR bad => ih (Nat.shiftRight CUR 32)
      (Nat.lor bad (Nat.lor (Nat.sub (Nat.succ (Nat.mod CUR 65536)) nA)
        (Nat.xor (Nat.add DIGK(p, K, FLD(CUR, 1)) DIG(p, WT, a))
                 (Nat.add DIG(p, WT, FLD(AS, Nat.mod CUR 65536)) p.Z)))))
    m CUR bad

/-- rows of the transported runners; `jj = sc * j`, `c0 = 2 sc + 1 + jj` -/
def loopRows (p : Par) (K VT AS BS k m nA nB nval jf jj c0 CUR WT bad : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Nat) (fun CUR WT bad => loopA p K WT VT AS BS m nA nB nval CUR bad)
    (fun t ih CUR WT bad =>
      (fun Lt : Nat => ih (Nat.shiftRight CUR 16)
        (Nat.add (Nat.add WT (Nat.shiftLeft Lt (Nat.mul p.RS (Nat.succ t))))
          (Nat.shiftLeft (Nat.sub (Nat.add Lt (Nat.shiftLeft p.scm2 (Nat.mul p.W (Nat.succ t)))) jf) (Nat.mul p.RS (Nat.add m (Nat.succ t)))))
        (Nat.lor bad (Nat.sub (Nat.add (Nat.mul p.sc (Nat.mod CUR 65536)) c0) p.QLIM)))
      (Nat.add (Nat.sub (Nat.sub p.Z (Nat.shiftLeft p.beta (Nat.mul p.W (Nat.succ t)))) (Nat.shiftLeft jj (Nat.mul p.W (Nat.add p.n t))))
        (Nat.shiftLeft (Nat.sub (Nat.add p.bp1 (Nat.mul p.sc (Nat.shiftRight (Nat.succ (Nat.mod CUR 65536)) 1)))
            (Nat.mul (Nat.mul 2 (Nat.mod (Nat.mod CUR 65536) 2)) (Nat.mul p.sc (Nat.shiftRight (Nat.succ (Nat.mod CUR 65536)) 1))))
          (Nat.mul p.W (Nat.succ t)))))
    k CUR WT bad

/-- window rows, then the runner rows -/
def rowsStart (p : Par) (K AS BS k w nA nB CUR jf VT nval bad : Nat) : Nat :=
  loopRows p K VT AS BS k (Nat.succ k) nA nB nval jf (Nat.mul p.sc FLD(p.WJ, w))
    (Nat.add p.c2sc1 (Nat.mul p.sc FLD(p.WJ, w))) CUR
    (Nat.add (Nat.sub (Nat.add p.Z FLD(p.WA, w)) 64)
      (Nat.shiftLeft (Nat.sub (Nat.sub (Nat.add p.Z FLD(p.WB, w)) 64) jf) (Nat.mul p.RS (Nat.succ k))))
    bad

/-- case `bid > 0`: jump form and validity rows from the base-4 digits of `bid` -/
def jvPos (p : Par) (K AS BS k w nA nB bid cnt CUR bad : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat)
    (fun jf bad =>
      Nat.rec (motive := fun _ => Nat → Nat) (fun VT => rowsStart p K AS BS k w nA nB CUR jf VT cnt bad)
        (fun q ih VT => ih (Nat.add VT (Nat.shiftLeft
          (Nat.sub (Nat.add p.Z (Nat.shiftLeft (Nat.mul p.sc (Nat.mod (Nat.shiftRight bid (Nat.mul 2 q)) 4)) (Nat.mul p.W (Nat.add (Nat.succ k) q)))) jf)
          (Nat.mul p.RS q))))
        cnt 0)
    (fun q ih jf bad =>
      ih (Nat.add jf (Nat.shiftLeft (Nat.mul 2 (Nat.mod (Nat.shiftRight bid (Nat.mul 2 q)) 4)) (Nat.mul p.W (Nat.add (Nat.succ k) q))))
         (Nat.lor bad (Nat.sub 1 (Nat.mod (Nat.shiftRight bid (Nat.mul 2 q)) 4))))
    cnt 0 bad

/-- case `bid = 0` (`jvZero`): `l` doubles, validity rows for `s = 1 .. cnt-1` -/
def jvZero (p : Par) (K AS BS k w nA nB cnt CUR bad : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat)
    (fun l VT => rowsStart p K AS BS k w nA nB CUR l VT (Nat.pred cnt) bad)
    (fun t ih l VT =>
      ih (Nat.add (Nat.mul 2 l) (Nat.shiftLeft 2 (Nat.mul p.W (Nat.sub p.n1 (Nat.sub (Nat.pred cnt) t)))))
         (Nat.add VT (Nat.shiftLeft
            (Nat.sub (Nat.add p.Z (Nat.shiftLeft p.scm2 (Nat.mul p.W (Nat.sub p.n1 (Nat.sub (Nat.pred cnt) t))))) l)
            (Nat.mul p.RS (Nat.pred (Nat.sub (Nat.pred cnt) t))))))
    (Nat.pred cnt)
    (Nat.shiftLeft (Nat.mul 2 (Nat.sub 1 (Nat.sub 1 cnt))) (Nat.mul p.W p.n1)) 0

def leafGo (p : Par) (K k w nA nB bid AS : Nat) : Nat :=
  Bool.rec (motive := fun _ => Nat)
    (jvPos p K AS (Nat.shiftRight AS (Nat.mul 16 nA)) k w nA nB bid (Nat.sub p.n1 k)
      (Nat.shiftRight (Nat.shiftRight AS (Nat.mul 16 nA)) (Nat.mul 16 nB))
      (Nat.lor (Nat.sub (Nat.succ k) p.n) (Nat.sub (Nat.succ w) p.NW)))
    (jvZero p K AS (Nat.shiftRight AS (Nat.mul 16 nA)) k w nA nB (Nat.sub p.n1 k)
      (Nat.shiftRight (Nat.shiftRight AS (Nat.mul 16 nA)) (Nat.mul 16 nB))
      (Nat.lor (Nat.sub (Nat.succ k) p.n) (Nat.sub (Nat.succ w) p.NW)))
    (Nat.beq bid 0)

def leafBad (p : Par) (K S : Nat) : Nat :=
  leafGo p (Nat.add (Nat.shiftLeft K p.RS) p.Z) (Nat.mod S 65536) FLD(S, 1) FLD(S, 2) FLD(S, 3) FLD(S, 4) (Nat.shiftRight S 80)

/-! ### the machine: one structural recursion over the token list, explicit stack -/
def fin (rest H : List Nat) : Bool :=
  List.rec (motive := fun _ => Bool) (List.rec (motive := fun _ => Bool) true (fun _ _ _ => false) H) (fun _ _ _ => false) rest

def pop (rest : List Nat) (ih : Nat → Nat → List Nat → List Nat → Bool) (stk H : List Nat) : Bool :=
  List.rec (motive := fun _ => Bool) (fin rest H)
    (fun Tp r1 _ => List.rec (motive := fun _ => Bool) false (fun Kp r2 _ => ih Tp Kp r2 H) r1) stk

def caseLem (p : Par) (tok : Nat) (ih : Nat → Nat → List Nat → List Nat → Bool) (T K : Nat) (stk H : List Nat) : Bool :=
  Bool.rec (motive := fun _ => Bool) false
    (ih T (Nat.add (Nat.shiftLeft K p.RS) (Nat.add (Nat.mod (Nat.shiftRight tok 35) p.XL) p.XL)) stk H)
    (Nat.beq (fkBad p T (Nat.mod (Nat.shiftRight tok 35) p.XL) (Nat.shiftRight tok p.S0)) 0)

def caseCut (p : Par) (tok : Nat) (ih : Nat → Nat → List Nat → List Nat → Bool) (T K : Nat) (stk H : List Nat) : Bool :=
  Bool.rec (motive := fun _ => Bool) false
    (ih (Nat.add (Nat.shiftLeft T p.RS) (Nat.add (Nat.sub p.b2ones (Nat.mod (Nat.shiftRight tok 35) p.XL)) p.XL)) K
      (List.cons (Nat.add (Nat.shiftLeft T p.RS) (Nat.shiftRight tok 35))
        (List.cons (Nat.add (Nat.shiftLeft K p.RS) (Nat.shiftRight tok 35)) stk)) H)
    (Nat.beq (Nat.lor (Nat.lor (Nat.xor (Nat.shiftRight tok p.S0) 1)
        (Nat.land (Nat.mod (Nat.shiftRight tok 35) p.XL) p.hiG))
        (Nat.land (Nat.sub p.b2ones (Nat.mod (Nat.shiftRight tok 35) p.XL)) p.hiG)) 0)

def caseLeaf (p : Par) (tok : Nat) (rest : List Nat) (ih : Nat → Nat → List Nat → List Nat → Bool) (K : Nat) (stk H : List Nat) : Bool :=
  Bool.rec (motive := fun _ => Bool) false (pop rest ih stk H) (Nat.beq (leafBad p K (Nat.shiftRight tok 35)) 0)

def caseHole (rest : List Nat) (ih : Nat → Nat → List Nat → List Nat → Bool) (T : Nat) (stk H : List Nat) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun h H' _ => Bool.rec (motive := fun _ => Bool) false (pop rest ih stk H') (Nat.beq T h)) H

def run (p : Par) (toks : List Nat) : Nat → Nat → List Nat → List Nat → Bool :=
  List.rec (motive := fun _ => Nat → Nat → List Nat → List Nat → Bool) (fun _ _ _ _ => false)
    (fun tok rest ih T K stk H =>
      Nat.rec (motive := fun _ => Bool) (caseLem p tok ih T K stk H)
        (fun t1 _ => Nat.rec (motive := fun _ => Bool) (caseCut p tok ih T K stk H)
          (fun t2 _ => Nat.rec (motive := fun _ => Bool) (caseLeaf p tok rest ih K stk H)
            (fun _ _ => caseHole rest ih T stk H) t2) t1)
        (Nat.mod tok 8))
    toks

/-- start table check, identical to `tableOKQ` (without `parOK`, which is a per-item fact) -/
def tableOK (p : Par) (T n : Nat) : Bool :=
  Bool.rec (motive := fun _ => Bool) false
    (Nat.beq (Nat.lor (Nat.lor
      (Nat.land T (Nat.mul (Nat.div (Nat.sub (Nat.pow p.X n) 1) (Nat.sub p.X 1)) p.hiG))
      (Nat.land T (Nat.mul (Nat.div (Nat.sub (Nat.pow p.X n) 1) (Nat.sub p.X 1)) (Nat.mul (Nat.sub p.B 2) p.XL))))
      (Nat.xor (Nat.land T (Nat.mul (Nat.div (Nat.sub (Nat.pow p.X n) 1) (Nat.sub p.X 1)) p.XL))
        (Nat.mul (Nat.div (Nat.sub (Nat.pow p.X n) 1) (Nat.sub p.X 1)) p.XL))) 0)
    (Nat.blt T (Nat.pow p.X n))

def runChunkKC (p : Par) (toks : List Nat) (T0 n0 : Nat) (hs : List Nat) : Bool :=
  Bool.rec (motive := fun _ => Bool) false (run p toks T0 0 List.nil hs) (tableOK p T0 n0)

def PAR : Par := mkPar 88 13 12 54 7 7 9 13
  0x7000400030002000300020001000600050004000300020001 0xb003800380038004a004a004a001d002f0041004100410041
  0x12003f003f003f005100510051002400360048004800480048
end
end KC2
