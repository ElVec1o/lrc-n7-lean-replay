import LRSpectrumFull.Delta5.Packed.Core

/-!
# Packed.Core2: the packed checker with the corrected exact-fix test

`Core.fix1` accepts a fix when `coef * P * 2^40 + sig * Q < thr * Q`, where `thr = T0 * 2^40 + e` and `e = 1` for the non-strict
leaves.  For the exact (non-integer) quotient `coef * P * 2^40 / Q` this is weaker than the required `<= T0 * 2^40 - sig`
by up to one unit, so that test is not sound for `e = 1`.  Here the test is `coef * P * 2^40 + (sig + e) * Q < thr * Q + e`,
which for `e = 1` is exactly `coef * P * 2^40 + sig * Q <= T0 * 2^40 * Q` (both sides are integers) and for `e = 0` is the original.
Everything else is copied from `Core` unchanged.
-/

namespace Delta5.Packed
open Delta5.N7K4 (lgetN)
open Delta5.N7K4.Fast (shapeOK kfOf cOf decode)

/-- one exact fix token `u` (corrected test) -/
def fix1S (D Kf X sig thr t s e u : Nat) : Nat :=
  Option.casesOn (motive := fun _ => Nat) (pathG X (fld u 4 3) (fld u 8 4) (fld u 0 3) (Nat.shiftRight u 12) 1 1) 0
    (fun PQ => cond (Nat.ble (fld u 0 3) s && Nat.ble (fld u 4 3) s &&
        Nat.blt (Nat.add (Nat.mul (Nat.mul (Nat.mul Kf (Nat.add (Nat.mul D (mOf t (fld u 4 3))) 1)) PQ.1) ONEK)
                  (Nat.mul (Nat.add (lane sig (Nat.mul 8 (fld u 0 3))) e) PQ.2))
                (Nat.add (Nat.mul (lane thr (Nat.mul 8 (fld u 0 3))) PQ.2) e))
      (Nat.shiftLeft H (Nat.mul 128 (Nat.add (Nat.mul 8 (fld u 0 3)) (fld u 4 3)))) 0)

def fixesS (D Kf X sig thr t s e : Nat) : Nat → Nat → Nat → Nat × Nat
  | 0, acc, r => (acc, r)
  | n + 1, acc, r => fixesS D Kf X sig thr t s e n (Nat.lor acc (fix1S D Kf X sig thr t s e (Nat.land r TMASK))) (Nat.shiftRight r 320)

def leafQS (D M X t r s g Kf e sig thr : Nat) : Option Nat :=
  match fixesS D Kf X sig thr t s e (fld t 12 8) 0 r with
  | (FIX, r2) =>
    cond (Nat.beq (Nat.land thr HIMASK) 0 &&
          Nat.beq (Nat.land (flt sig thr) (capM s g)) (capM s g) &&
          Nat.beq (Nat.land (Nat.lor (pairsF D Kf M sig thr t s) FIX) (slowP s)) (slowP s))
      (some r2) none

def leafRS (D M X t r s g Kf c e : Nat) : Option Nat :=
  leafQS D M X t r s g Kf e (sigv M s g Kf c) (thrv D Kf e s g (msv t s))

def leafPS (D M X t r : Nat) : Option Nat :=
  cond (Nat.ble (fld t 4 4) 7 && shapeOK D (fld t 4 4) (fld t 8 4) && Nat.blt (mOf t 0) 2 && Nat.blt D 256 && Nat.ble 3 D)
    (leafRS D M X t r (Nat.sub 7 (fld t 4 4)) (fld t 8 4) (kfOf D (Nat.sub (fld t 4 4) (fld t 8 4)))
      (cOf D (Nat.sub (fld t 4 4) (fld t 8 4))) (cond (Nat.ble 2 (Nat.sub (fld t 4 4) (fld t 8 4))) 0 1))
    none

def stepS (D : Nat) (rec : Nat → Nat → Nat → List (Nat × Nat) → Res) (M X code : Nat) (H : List (Nat × Nat)) : Res :=
  cond (Nat.beq (fld code 0 4) 1) (splitStep rec M X (Nat.land code TMASK) (Nat.shiftRight code 320) H)
    (cond (Nat.beq (fld code 0 4) 2)
      (Option.casesOn (motive := fun _ => Res) (leafPS D M X (Nat.land code TMASK) (Nat.shiftRight code 320)) none (fun r => some (r, H)))
      (cond (Nat.beq (fld code 0 4) 3) (holeStep M X (Nat.shiftRight code 320) H) none))

def goS (D n : Nat) : Nat → Nat → Nat → List (Nat × Nat) → Res :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → List (Nat × Nat) → Res) (fun _ _ _ _ => none) (fun _ ih => stepS D ih) n

def chkS (D M X : Nat) (H : List (Nat × Nat)) (code : Nat) : Bool :=
  Option.casesOn (motive := fun _ => Bool) (goS D 200 M X code H) false
    (fun res => Nat.beq res.1 0 && List.casesOn (motive := fun _ => Bool) res.2 true (fun _ _ => false))

end Delta5.Packed
