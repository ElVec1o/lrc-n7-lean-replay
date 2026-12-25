import Mathlib
import LRSpectrumFull.Delta5.Packed.S7D

/-!
# Packed.Ext1: canonical tokens and a variable-length token format

Core Lean only for the computational part (raw `Nat` primitives), so the kernel's GMP acceleration applies.

* `canonF code` : kernel-checkable canonicity of a fixed-format (320 bits per token) stream: every field the walker does not read is zero
  (`Core2.chkS` ignores such fields; its soundness does not need this, canonicity makes the encoding of a certificate unique).
* `expand c` : decoder of the compact (variable-length) stream.  Bit layout, read from bit 0; the stream ends with one sentinel bit `1`
  (so `c = 1` is the empty stream and no token may consume the sentinel):
  * hole `3` (2 bits);
  * split `1` (2) `i` (3) `j` (3) `w` (2) `lp` (6) `lq` (6) `p` (lp bits, top bit set, `1 <= lp <= 32`) `q` (lq bits, top bit set);
  * leaf `2` (2) `f` (3) `g` (3) `nfix` (7) `wm` (6) `m_0 .. m_{7-f}` (`wm` bits each, `wm` minimal: the or of the m's has bit `wm-1` set)
    followed by `nfix` fix tokens `i` (3) `j` (3) `L` (4) `k_1 .. k_L` (3 each).
  `expand` writes the fixed 320-bit tokens of `Core`/`Core2` (so every unread field is zero by construction).
* `chkV` = `chkS (expand c)`; `chkV_sem` is `chkS_sem` composed with nothing else (the soundness theorem does not depend on the decoder).
-/

namespace Delta5.Packed
open Delta5.N7K4.Fast (shapeOK)

/-! ## canonical fixed streams -/

def NIB8 : Nat := Nat.mul 8 (Nat.div (Nat.sub (Nat.shiftLeft 1 308) 1) 15)

def canonFix (n : Nat) : Nat → Option Nat :=
  Nat.rec (motive := fun _ => Nat → Option Nat) (fun c => some c)
    (fun _ ih c =>
      cond (Nat.beq (Nat.land (Nat.shiftRight (Nat.land c TMASK) 12) NIB8) 0 && Nat.blt (fld (Nat.land c TMASK) 0 4) 8 &&
            Nat.blt (fld (Nat.land c TMASK) 4 4) 8 && Nat.ble (fld (Nat.land c TMASK) 8 4) 8 &&
            Nat.beq (Nat.shiftRight (Nat.land c TMASK) (Nat.add 12 (Nat.mul 4 (fld (Nat.land c TMASK) 8 4)))) 0)
        (ih (Nat.shiftRight c 320)) none) n

def canonTok (rec : Nat → Bool) (c : Nat) : Bool :=
  cond (Nat.beq c 0) true
    (cond (Nat.beq (fld c 0 4) 3) (Nat.beq (Nat.land c TMASK) 3 && rec (Nat.shiftRight c 320))
      (cond (Nat.beq (fld c 0 4) 1)
        (Nat.beq (Nat.shiftRight (Nat.land c TMASK) 80) 0 && Nat.beq (fld c 14 2) 0 && Nat.blt (fld c 4 4) 8 && Nat.blt (fld c 8 4) 8 &&
          rec (Nat.shiftRight c 320))
        (cond (Nat.beq (fld c 0 4) 2)
          (cond (Nat.ble (fld c 4 4) 7 && Nat.ble (fld c 8 4) 7 && Nat.beq (fld c 20 12) 0 &&
                 Nat.beq (Nat.shiftRight (Nat.land c TMASK) (Nat.add 32 (Nat.mul 32 (Nat.sub 8 (fld c 4 4))))) 0)
            (Option.casesOn (motive := fun _ => Bool) (canonFix (fld c 12 8) (Nat.shiftRight c 320)) false rec)
            false)
          false)))

def canonGo (n : Nat) : Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Bool) (fun c => Nat.beq c 0) (fun _ ih => canonTok ih) n

def canonF (code : Nat) : Bool := canonGo 8192 code

/-- the fixed-format checker plus canonicity -/
def chkC (D M X : Nat) (H : List (Nat × Nat)) (code : Nat) : Bool := canonF code && chkS D M X H code

theorem chkC_sem (D : ℕ) (hD : 3 ≤ D) (M X : ℕ) (H : List (ℕ × ℕ)) (code : ℕ) (hM : InvM M)
    (h : chkC D M X H code = true) (hH : ∀ h ∈ H, SemP D h.1 h.2) : SemP D M X := by
  unfold chkC at h
  simp only [Bool.and_eq_true] at h
  exact chkS_sem D hD M X H code hM h.2 hH

/-! ## the compact decoder

Written as a sequential reader: every read returns the field and the rest of the stream (this is what `Ext2` proves correct). -/

/-- the first `n` fields (`w` bits each): (or of them, re-spread to the fixed positions `k, k + 32, ..`, rest of the stream) -/
def rdMs : Nat → Nat → Nat → Nat → Nat × Nat × Nat
  | c, _, 0, _ => (0, 0, c)
  | c, w, n + 1, k =>
    match rdMs (Nat.shiftRight c w) w n (Nat.add k 32) with
    | (o, sp, r) => (Nat.lor (fld c 0 w) o, Nat.add (Nat.shiftLeft (fld c 0 w) k) sp, r)

/-- `n` path nodes (3 bits each) re-spread to nibbles at `k, k + 4, ..`, rest of the stream -/
def rdK : Nat → Nat → Nat → Nat × Nat
  | c, 0, _ => (0, c)
  | c, n + 1, k =>
    match rdK (Nat.shiftRight c 3) n (Nat.add k 4) with
    | (sp, r) => (Nat.add (Nat.shiftLeft (fld c 0 3) k) sp, r)

/-- split token (after the 2-bit tag has been read): (fixed token, rest of the stream) -/
def splitTok (c : Nat) : Option (Nat × Nat) :=
  let c1 := Nat.shiftRight c 2
  let c2 := Nat.shiftRight c1 3
  let c3 := Nat.shiftRight c2 3
  let c4 := Nat.shiftRight c3 2
  let c5 := Nat.shiftRight c4 6
  let c6 := Nat.shiftRight c5 6
  let p := fld c6 0 (fld c4 0 6)
  let c7 := Nat.shiftRight c6 (fld c4 0 6)
  let q := fld c7 0 (fld c5 0 6)
  cond (Nat.blt 0 (fld c4 0 6) && Nat.ble (fld c4 0 6) 32 && Nat.blt 0 (fld c5 0 6) && Nat.ble (fld c5 0 6) 32 &&
        Nat.beq (Nat.shiftRight p (Nat.sub (fld c4 0 6) 1)) 1 && Nat.beq (Nat.shiftRight q (Nat.sub (fld c5 0 6) 1)) 1)
    (some (Nat.add (Nat.add 1 (Nat.shiftLeft (fld c1 0 3) 4))
             (Nat.add (Nat.add (Nat.shiftLeft (fld c2 0 3) 8) (Nat.shiftLeft (fld c3 0 2) 12))
               (Nat.add (Nat.shiftLeft p 16) (Nat.shiftLeft q 48))),
           Nat.shiftRight c7 (fld c5 0 6)))
    none

/-- leaf header and laps: (fixed token, rest of the stream, number of fix tokens that follow) -/
def leafTok (c : Nat) : Option (Nat × Nat × Nat) :=
  let c1 := Nat.shiftRight c 2
  let c2 := Nat.shiftRight c1 3
  let c3 := Nat.shiftRight c2 3
  let c4 := Nat.shiftRight c3 7
  let c5 := Nat.shiftRight c4 6
  match rdMs c5 (fld c4 0 6) (Nat.sub 8 (fld c1 0 3)) 32 with
  | (o, sp, r) =>
    cond (Nat.ble (fld c4 0 6) 32 &&
          (Nat.beq (fld c4 0 6) 0 || Nat.beq (Nat.shiftRight o (Nat.sub (fld c4 0 6) 1)) 1))
      (some (Nat.add (Nat.add 2 (Nat.shiftLeft (fld c1 0 3) 4))
               (Nat.add (Nat.add (Nat.shiftLeft (fld c2 0 3) 8) (Nat.shiftLeft (fld c3 0 7) 12)) sp), r, fld c3 0 7))
      none

/-- `n` compact fix tokens; every step must leave a non-empty remainder (the sentinel) -/
def expFix (n : Nat) : Nat → Nat → Nat → Option (Nat × Nat × Nat) :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Option (Nat × Nat × Nat)) (fun c acc pos => some (c, acc, pos))
    (fun _ ih c acc pos =>
      match rdK (Nat.shiftRight (Nat.shiftRight (Nat.shiftRight c 3) 3) 4) (fld (Nat.shiftRight (Nat.shiftRight c 3) 3) 0 4) 12 with
      | (sp, r) =>
        cond (Nat.blt 0 r)
          (ih r (Nat.add acc (Nat.shiftLeft (Nat.add (Nat.add (fld c 0 3) (Nat.shiftLeft (fld (Nat.shiftRight c 3) 0 3) 4))
              (Nat.add (Nat.shiftLeft (fld (Nat.shiftRight (Nat.shiftRight c 3) 3) 0 4) 8) sp)) pos))
            (Nat.add pos 320))
          none) n

def expStep (rec : Nat → Nat → Nat → Option Nat) (c acc pos : Nat) : Option Nat :=
  cond (Nat.beq c 1) (some acc)
    (cond (Nat.beq (fld c 0 2) 3)
      (cond (Nat.blt 0 (Nat.shiftRight c 2)) (rec (Nat.shiftRight c 2) (Nat.add acc (Nat.shiftLeft 3 pos)) (Nat.add pos 320)) none)
      (cond (Nat.beq (fld c 0 2) 1)
        (Option.casesOn (motive := fun _ => Option Nat) (splitTok c) none
          (fun r => cond (Nat.blt 0 r.2) (rec r.2 (Nat.add acc (Nat.shiftLeft r.1 pos)) (Nat.add pos 320)) none))
        (cond (Nat.beq (fld c 0 2) 2)
          (Option.casesOn (motive := fun _ => Option Nat) (leafTok c) none
            (fun r => cond (Nat.blt 0 r.2.1)
              (Option.casesOn (motive := fun _ => Option Nat)
                (expFix r.2.2 r.2.1 (Nat.add acc (Nat.shiftLeft r.1 pos)) (Nat.add pos 320)) none
                (fun s => rec s.1 s.2.1 s.2.2))
              none))
          none)))

def expGo (n : Nat) : Nat → Nat → Nat → Option Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Option Nat) (fun _ _ _ => none) (fun _ ih => expStep ih) n

/-- compact stream (with its sentinel bit) to fixed 320-bit-token stream -/
def expand (c : Nat) : Option Nat := expGo 8192 c 0 0

/-- the checker on a compact stream (canonical by construction, plus the fixed canonicity test as belt and braces) -/
def chkV (D M X : Nat) (H : List (Nat × Nat)) (c : Nat) : Bool :=
  Option.casesOn (motive := fun _ => Bool) (expand c) false (fun code => canonF code && chkS D M X H code)

theorem chkV_sem (D : ℕ) (hD : 3 ≤ D) (M X : ℕ) (H : List (ℕ × ℕ)) (c : ℕ) (hM : InvM M)
    (h : chkV D M X H c = true) (hH : ∀ h ∈ H, SemP D h.1 h.2) : SemP D M X := by
  unfold chkV at h
  cases he : expand c with
  | none => rw [he] at h; simp at h
  | some code =>
    rw [he] at h
    simp only [Bool.and_eq_true] at h
    exact chkS_sem D hD M X H code hM h.2 hH

/-- piece statement for the compact format -/
theorem piece_semV (M X c : ℕ) (H : List (ℕ × ℕ)) (hinv : invB M = true)
    (hchk : chkV 9 M X H c = true) (hH : AllP 9 H) : SemP 9 M X :=
  chkV_sem 9 (by norm_num) M X H c (invB_sound M hinv) hchk (allP_mem 9 H hH)

theorem piece_semC (M X c : ℕ) (H : List (ℕ × ℕ)) (hinv : invB M = true)
    (hchk : chkC 9 M X H c = true) (hH : AllP 9 H) : SemP 9 M X :=
  chkC_sem 9 (by norm_num) M X H c (invB_sound M hinv) hchk (allP_mem 9 H hH)

/-- a box: the root matrices of the region constraints `cs` carry the semantic content of the root piece -/
theorem box_hit (cs : List (ℕ × ℕ × ℕ × ℕ)) (M X : ℕ) (hroot : rootOKS cs M X = true) (hsem : SemP 9 M X)
    (z : ℕ → ℝ) (hz0 : z 0 = 1) (hpos : ∀ k, k ≤ 7 → 0 < z k) (hc : ConsP z cs) : Delta5.N7K4.Hit 9 z := by
  obtain ⟨_, hV, hX⟩ := rootOKS_valid z hpos cs M X hroot hc
  exact hsem z hz0 hpos hV hX

end Delta5.Packed
