import LRSpectrumFull.Delta5.N7K4.Fast

/-!
# N7K4S.CCore: the stream checker with the counted measure leaf (computational part, core Lean only)

`goC` is `Core.go` with one more token:
* `4 f g m_0 .. m_{7-f} n_1 .. n_{f-g}` : counted leaf `(f,g,m,n)` of Theorem F' (N7K4_SHORT/PROOFS.md section 3),
  tested by `leafCOK`: weights `WlN ns g` (nested `2^t`, measure runners `2^(g+1) n_k`), `Kf = 1`, all relations strict,
  extra test (C2) `2 Σ_j n_j M[k][j] < D n_k` for the measure runners `k` (with `M[k][k] = 1`).
Tokens 1, 2, 3 are exactly those of `Core.go`.
-/

namespace Delta5.N7K4S.CCore
open Delta5.N7K4

/-- weights: nested runners `2, 4, .., 2^g`, then the measure runners `2^(g+1) n_k` -/
def WlN (ns : List Nat) : Nat → List Nat
  | 0 => ns.map (fun w => 2 * w)
  | g + 1 => 2 :: (WlN ns g).map (fun w => 2 * w)

/-- the entry `M[i][k]`, with the diagonal read as `1/1` -/
def entD (M : Mat) (i k : Nat) : Nat := cond (Nat.beq i k) oneE (ent M i k)

def wsigD (M : Mat) (i : Nat) : Nat → List Nat → Nat × Nat
  | _, [] => (0, 1)
  | k0, w :: W =>
      match wsigD M i (k0 + 1) W with
      | (n, d) =>
        cond (Nat.beq (eP (entD M i k0)) 0) (0, 0)
          (n * eQ (entD M i k0) + w * eP (entD M i k0) * d, d * eQ (entD M i k0))

def capsOKN (D : Nat) (M : Mat) (ns : List Nat) : Nat → Nat → Bool
  | 0, _ => true
  | g + 1, k0 =>
    (match wsig M k0 (k0 + 1) (WlN ns g) with
      | (n, d) => Nat.blt 0 d && Nat.blt n ((D - 2) * d)) && capsOKN D M ns g (k0 + 1)

/-- (C2) for the measure runner number `idx` (runner `k0 + idx`) -/
def c2row (D : Nat) (M : Mat) (ns : List Nat) (k0 idx : Nat) : Bool :=
  match wsigD M (k0 + idx) k0 ns with
  | (n, d) => Nat.blt 0 d && Nat.blt (2 * n) (D * lgetN ns idx * d)

def leafCOK (D : Nat) (M : Mat) (f g : Nat) (ms ns : List Nat) : Bool :=
  Nat.ble f 7 && Nat.blt g f && Nat.beq ns.length (f - g) && allLt (fun idx => Nat.blt 0 (lgetN ns idx)) (f - g) &&
    Nat.blt (lgetN ms 0) 2 &&
    allLt (fun i => rowOK D 1 true M ms (WlN ns g) (7 - f) i) (7 - f + 1) &&
    capsOKN D M ns g (7 - f + 1) &&
    allLt (fun idx => c2row D M ns (7 - f + g + 1) idx) (f - g)

def goC (D : Nat) : Nat → Mat → List Nat → List Mat → Option (List Nat × List Mat)
  | 0, _, _, _ => none
  | n + 1, M, s, H =>
    match s with
    | 1 :: i :: j :: p :: q :: c1 :: r1 =>
      cond (Nat.blt 0 p && Nat.blt 0 q && Nat.blt i 8 && Nat.blt j 8)
        (match r1.drop c1 with
          | c2 :: r3 =>
            match goC D n (applyIdx M i j (redE p q) M (r1.take c1)) (r3.drop c2) H with
            | some (s2, H2) => goC D n (applyIdx M j i (redE q p) M (r3.take c2)) s2 H2
            | none => none
          | [] => none)
        none
    | 2 :: f :: g :: r =>
      cond (leafOK D M f g (r.take (8 - f))) (some (r.drop (8 - f), H)) none
    | 3 :: r =>
      match H with
      | h :: H' => if M = h then some (r, H') else none
      | [] => none
    | 4 :: f :: g :: r =>
      cond (leafCOK D M f g (r.take (8 - f)) ((r.drop (8 - f)).take (f - g)))
        (some ((r.drop (8 - f)).drop (f - g), H)) none
    | _ => none

def chkC (D : Nat) (M : Mat) (H : List Mat) (s : List Nat) : Bool :=
  match goC D 1000 M s H with
  | some ([], []) => true
  | _ => false

def chkCP (D : Nat) (M : Nat) (H : List Nat) (code n : Nat) : Bool := chkC D M H (Delta5.N7K4.Fast.decode code n)

end Delta5.N7K4S.CCore
