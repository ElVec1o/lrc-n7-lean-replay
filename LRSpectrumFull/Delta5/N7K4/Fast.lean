import LRSpectrumFull.Delta5.N7K4.Core

/-!
# N7K4.Fast: the same checker written with raw `Nat` primitives (kernel speed)

Every function of `Core` is rewritten with `Nat.add`, `Nat.mul`, `Nat.div`, ... instead of the
`HAdd`/`HMul`/... instance chain and with `nat_lit` numerals, so the kernel's GMP acceleration fires without
instance unfolding.  Soundness: `Fast.chk = Core.chk` (module `FastEq`).
-/

namespace Delta5.N7K4.Fast
open Delta5.N7K4 (T TT noB oneE lgetN)

def eP (e : Nat) : Nat := Nat.div e T
def eQ (e : Nat) : Nat := Nat.mod e T

def mkE (p q : Nat) : Nat := cond (Nat.blt p T && Nat.blt q T) (Nat.add (Nat.mul p T) q) (nat_lit 1)

def redE (p q : Nat) : Nat := mkE (Nat.div p (Nat.gcd p q)) (Nat.div q (Nat.gcd p q))

def mulE (x y : Nat) : Nat :=
  cond (Nat.beq (eP x) (nat_lit 0) || Nat.beq (eP y) (nat_lit 0)) noB
    (redE (Nat.mul (eP x) (eP y)) (Nat.mul (eQ x) (eQ y)))

def dig (M k : Nat) : Nat := Nat.mod (Nat.div M (Nat.pow TT k)) TT

def ent (M a b : Nat) : Nat := dig M (Nat.add (Nat.mul (nat_lit 8) a) b)

def setd (M k v : Nat) : Nat :=
  Nat.add (Nat.sub M (Nat.mul (dig M k) (Nat.pow TT k))) (Nat.mul v (Nat.pow TT k))

def applyIdx (Mo : Nat) (i j : Nat) (c : Nat) : Nat → List Nat → Nat
  | M, [] => M
  | M, k :: ks =>
    applyIdx Mo i j c (setd M k (mulE (mulE (ent Mo (Nat.div k (nat_lit 8)) i) c) (ent Mo j (Nat.mod k (nat_lit 8))))) ks

def kfOf (D r : Nat) : Nat := cond (Nat.ble r (nat_lit 1)) (nat_lit 1) (Nat.sub D (Nat.mul (nat_lit 2) r))
def cOf (D r : Nat) : Nat := cond (Nat.ble r (nat_lit 1)) (nat_lit 1) (Nat.sub D (nat_lit 2))

def Wl (Kf c : Nat) : Nat → Nat → List Nat
  | 0, r => List.replicate r (Nat.mul (nat_lit 2) c)
  | g + 1, r => (Nat.mul (nat_lit 2) Kf) :: (Wl Kf c g r).map (fun w => Nat.mul (nat_lit 2) w)

def wsig (M : Nat) (i : Nat) : Nat → List Nat → Nat × Nat
  | _, [] => (nat_lit 0, nat_lit 1)
  | k0, w :: W =>
      match wsig M i (Nat.add k0 (nat_lit 1)) W with
      | (n, d) =>
        cond (Nat.beq (eP (ent M i k0)) (nat_lit 0)) (nat_lit 0, nat_lit 0)
          (Nat.add (Nat.mul n (eQ (ent M i k0))) (Nat.mul (Nat.mul w (eP (ent M i k0))) d),
           Nat.mul d (eQ (ent M i k0)))

def relB (st : Bool) (x y : Nat) : Bool := cond st (Nat.blt x y) (Nat.ble x y)

def allLt (P : Nat → Bool) : Nat → Bool
  | 0 => true
  | n + 1 => P n && allLt P n

def shapeOK (D f g : Nat) : Bool :=
  cond (Nat.beq f (nat_lit 0)) (Nat.beq g (nat_lit 0))
    (Nat.blt g f && (Nat.beq (Nat.sub f g) (nat_lit 1) || Nat.blt (Nat.mul (nat_lit 2) (Nat.sub f g)) D))

def pairOK (D Kf : Nat) (st : Bool) (M : Nat) (ms : List Nat) (i j n d : Nat) : Bool :=
  Nat.blt (nat_lit 0) (eP (cond (Nat.beq i j) oneE (ent M i j))) &&
    relB st
      (Nat.add (Nat.mul (Nat.mul (Nat.mul (Nat.add (Nat.mul D (lgetN ms j)) (nat_lit 1)) Kf) (eP (cond (Nat.beq i j) oneE (ent M i j)))) d)
        (Nat.mul n (eQ (cond (Nat.beq i j) oneE (ent M i j)))))
      (Nat.mul (Nat.mul (Nat.mul (Nat.add (Nat.mul D (lgetN ms i)) (Nat.sub D (nat_lit 1))) Kf) (eQ (cond (Nat.beq i j) oneE (ent M i j)))) d)

def rowOK (D Kf : Nat) (st : Bool) (M : Nat) (ms : List Nat) (W : List Nat) (s i : Nat) : Bool :=
  match wsig M i (Nat.add s (nat_lit 1)) W with
  | (n, d) => Nat.blt (nat_lit 0) d && allLt (fun j => pairOK D Kf st M ms i j n d) (Nat.add s (nat_lit 1))

def capsOK (D Kf c : Nat) (st : Bool) (M : Nat) (r : Nat) : Nat → Nat → Bool
  | 0, _ => true
  | g + 1, k0 =>
    (match wsig M k0 (Nat.add k0 (nat_lit 1)) (Wl Kf c g r) with
      | (n, d) => Nat.blt (nat_lit 0) d && relB st n (Nat.mul (Nat.mul (Nat.sub D (nat_lit 2)) Kf) d)) &&
      capsOK D Kf c st M r g (Nat.add k0 (nat_lit 1))

def leafOK (D : Nat) (M : Nat) (f g : Nat) (ms : List Nat) : Bool :=
  Nat.ble f (nat_lit 7) && shapeOK D f g && Nat.blt (lgetN ms (nat_lit 0)) (nat_lit 2) &&
    allLt (fun i => rowOK D (kfOf D (Nat.sub f g)) (Nat.ble (nat_lit 2) (Nat.sub f g)) M ms
      (Wl (kfOf D (Nat.sub f g)) (cOf D (Nat.sub f g)) g (Nat.sub f g)) (Nat.sub (nat_lit 7) f) i)
      (Nat.add (Nat.sub (nat_lit 7) f) (nat_lit 1)) &&
    capsOK D (kfOf D (Nat.sub f g)) (cOf D (Nat.sub f g)) (Nat.ble (nat_lit 2) (Nat.sub f g)) M (Nat.sub f g) g
      (Nat.add (Nat.sub (nat_lit 7) f) (nat_lit 1))

def go (D : Nat) : Nat → Nat → List Nat → List Nat → Option (List Nat × List Nat)
  | 0, _, _, _ => none
  | n + 1, M, s, H =>
    match s with
    | 1 :: i :: j :: p :: q :: c1 :: r1 =>
      cond (Nat.blt (nat_lit 0) p && Nat.blt (nat_lit 0) q && Nat.blt i (nat_lit 8) && Nat.blt j (nat_lit 8))
        (match r1.drop c1 with
          | c2 :: r3 =>
            match go D n (applyIdx M i j (redE p q) M (r1.take c1)) (r3.drop c2) H with
            | some (s2, H2) => go D n (applyIdx M j i (redE q p) M (r3.take c2)) s2 H2
            | none => none
          | [] => none)
        none
    | 2 :: f :: g :: r =>
      cond (leafOK D M f g (r.take (Nat.sub (nat_lit 8) f))) (some (r.drop (Nat.sub (nat_lit 8) f), H)) none
    | 3 :: r =>
      match H with
      | h :: H' => if M = h then some (r, H') else none
      | [] => none
    | _ => none

def chk (D : Nat) (M : Nat) (H : List Nat) (s : List Nat) : Bool :=
  match go D (nat_lit 1000) M s H with
  | some ([], []) => true
  | _ => false


/-! ## packed streams: a stream of `n` tokens, each `< 2^32`, stored as ONE natural number (`token k` = digit `k`, base `2^32`).
Used by the chunk loader to keep the compiled `.olean` small; `chkP` is `chk` applied to the decoded list, so soundness is
that of `chk` (module `FastSem`). -/

def Wd : Nat := 4294967296

def decode (code : Nat) : Nat → List Nat
  | 0 => []
  | n + 1 => Nat.mod code Wd :: decode (Nat.div code Wd) n

def chkP (D : Nat) (M : Nat) (H : List Nat) (code n : Nat) : Bool := chk D M H (decode code n)

end Delta5.N7K4.Fast
