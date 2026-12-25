/-!
# N7K4.Core: the zone/stream checker (computational part, core Lean only)

Matrix entry `(p, q)` : `z a * q ≤ p * z b` (`p = 0`: no bound), packed as the digit `p * 2^128 + q < 2^256`.
A matrix is ONE natural number, `Σ_{k<64} digit_k * 2^(256 k)` (row `a`, column `b` at index `8 a + b`): every
intermediate value is a literal for the kernel (GMP arithmetic), which is what makes the kernel evaluation fast.  `go` walks a pre-order token stream:
* `1 i j p q c1 idx.. c2 idx..` : split on `z i q ≤ p z j`; child 1 gets the edge `(i,j,(p,q))`, child 2 the edge `(j,i,(q,p))`;
  the index lists name the matrix entries that are overwritten by `M[a][i] * c * M[j][b]` (any list is sound);
* `2 f g m_0 .. m_{7-f}` : leaf `(f,g,m)` of the free-top rule (Theorem F), tested by `leafOK`;
* `3` : hole, the current matrix must equal the next matrix of the hole list.
-/

namespace Delta5.N7K4

abbrev Mat := Nat

def T : Nat := 340282366920938463463374607431768211456   -- 2^128
def TT : Nat := 115792089237316195423570985008687907853269984665640564039457584007913129639936  -- 2^256

def eP (e : Nat) : Nat := e / T
def eQ (e : Nat) : Nat := e % T

/-- the digit `p T + q`, or the empty bound (digit 1 = `(0,1)`) if `p` or `q` does not fit in 128 bits -/
def mkE (p q : Nat) : Nat := cond (Nat.blt p T && Nat.blt q T) (p * T + q) 1

def noB : Nat := 1
def oneE : Nat := T + 1

def redE (p q : Nat) : Nat := mkE (p / Nat.gcd p q) (q / Nat.gcd p q)

def mulE (x y : Nat) : Nat :=
  cond (Nat.beq (eP x) 0 || Nat.beq (eP y) 0) noB (redE (eP x * eP y) (eQ x * eQ y))

/-- digit `k` of the packed matrix -/
def dig (M k : Nat) : Nat := (M / TT ^ k) % TT

def buildN (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => buildN f n + f n * TT ^ n

def build (f : Nat → Nat) : Nat := buildN f 64

def lgetN : List Nat → Nat → Nat
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, n + 1 => lgetN xs n

def memN (k : Nat) : List Nat → Bool
  | [] => false
  | x :: xs => Nat.beq k x || memN k xs

def ent (M : Mat) (a b : Nat) : Nat := dig M (8 * a + b)

/-- replace digit `k` of the packed matrix by `v` -/
def setd (M k v : Nat) : Nat := M - dig M k * TT ^ k + v * TT ^ k

/-- the entries in the index list are overwritten with `Mo[a][i] * c * Mo[j][b]` (`a = k / 8`, `b = k % 8`). -/
def applyIdx (Mo : Mat) (i j : Nat) (c : Nat) : Mat → List Nat → Mat
  | M, [] => M
  | M, k :: ks => applyIdx Mo i j c (setd M k (mulE (mulE (ent Mo (k / 8) i) c) (ent Mo j (k % 8)))) ks

def identMat : Mat := build (fun k => cond (Nat.beq (k / 8) (k % 8)) oneE noB)

/-! ## weights and the leaf test -/

def kfOf (D r : Nat) : Nat := cond (Nat.ble r 1) 1 (D - 2 * r)
def cOf (D r : Nat) : Nat := cond (Nat.ble r 1) 1 (D - 2)

def Wl (Kf c : Nat) : Nat → Nat → List Nat
  | 0, r => List.replicate r (2 * c)
  | g + 1, r => (2 * Kf) :: (Wl Kf c g r).map (fun w => 2 * w)

/-- `(n, d)` with `n / d ≥ Σ_t W_t * M[i][k0+t]`; `d = 0` if an entry is unbounded. -/
def wsig (M : Mat) (i : Nat) : Nat → List Nat → Nat × Nat
  | _, [] => (0, 1)
  | k0, w :: W =>
      match wsig M i (k0 + 1) W with
      | (n, d) =>
        cond (Nat.beq (eP (ent M i k0)) 0) (0, 0)
          (n * eQ (ent M i k0) + w * eP (ent M i k0) * d, d * eQ (ent M i k0))

def relB (st : Bool) (x y : Nat) : Bool := cond st (Nat.blt x y) (Nat.ble x y)

def allLt (P : Nat → Bool) : Nat → Bool
  | 0 => true
  | n + 1 => P n && allLt P n

def shapeOK (D f g : Nat) : Bool :=
  cond (Nat.beq f 0) (Nat.beq g 0)
    (Nat.blt g f && (Nat.beq (f - g) 1 || Nat.blt (2 * (f - g)) D))

/-- the pair test for row `i`, column `j` -/
def pairOK (D Kf : Nat) (st : Bool) (M : Mat) (ms : List Nat) (i j n d : Nat) : Bool :=
  Nat.blt 0 (eP (cond (Nat.beq i j) oneE (ent M i j))) &&
    relB st (((D * lgetN ms j + 1) * Kf) * eP (cond (Nat.beq i j) oneE (ent M i j)) * d + n * eQ (cond (Nat.beq i j) oneE (ent M i j)))
      (((D * lgetN ms i + (D - 1)) * Kf) * eQ (cond (Nat.beq i j) oneE (ent M i j)) * d)

def rowOK (D Kf : Nat) (st : Bool) (M : Mat) (ms : List Nat) (W : List Nat) (s i : Nat) : Bool :=
  match wsig M i (s + 1) W with
  | (n, d) => Nat.blt 0 d && allLt (fun j => pairOK D Kf st M ms i j n d) (s + 1)

def capsOK (D Kf c : Nat) (st : Bool) (M : Mat) (r : Nat) : Nat → Nat → Bool
  | 0, _ => true
  | g + 1, k0 =>
    (match wsig M k0 (k0 + 1) (Wl Kf c g r) with
      | (n, d) => Nat.blt 0 d && relB st n ((D - 2) * Kf * d)) && capsOK D Kf c st M r g (k0 + 1)

def leafOK (D : Nat) (M : Mat) (f g : Nat) (ms : List Nat) : Bool :=
  Nat.ble f 7 && shapeOK D f g && Nat.blt (lgetN ms 0) 2 &&
    allLt (fun i => rowOK D (kfOf D (f - g)) (Nat.ble 2 (f - g)) M ms (Wl (kfOf D (f - g)) (cOf D (f - g)) g (f - g)) (7 - f) i) (7 - f + 1) &&
    capsOK D (kfOf D (f - g)) (cOf D (f - g)) (Nat.ble 2 (f - g)) M (f - g) g (7 - f + 1)

/-! ## the stream walker -/

def go (D : Nat) : Nat → Mat → List Nat → List Mat → Option (List Nat × List Mat)
  | 0, _, _, _ => none
  | n + 1, M, s, H =>
    match s with
    | 1 :: i :: j :: p :: q :: c1 :: r1 =>
      cond (Nat.blt 0 p && Nat.blt 0 q && Nat.blt i 8 && Nat.blt j 8)
        (match r1.drop c1 with
          | c2 :: r3 =>
            match go D n (applyIdx M i j (redE p q) M (r1.take c1)) (r3.drop c2) H with
            | some (s2, H2) => go D n (applyIdx M j i (redE q p) M (r3.take c2)) s2 H2
            | none => none
          | [] => none)
        none
    | 2 :: f :: g :: r =>
      cond (leafOK D M f g (r.take (8 - f))) (some (r.drop (8 - f), H)) none
    | 3 :: r =>
      match H with
      | h :: H' => if M = h then some (r, H') else none
      | [] => none
    | _ => none

def chk (D : Nat) (M : Mat) (H : List Mat) (s : List Nat) : Bool :=
  match go D 1000 M s H with
  | some ([], []) => true
  | _ => false

end Delta5.N7K4
