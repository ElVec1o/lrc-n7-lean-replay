import Mathlib
import LRSpectrumFull.Delta5.N7.WLeafQ2A

/-!
# N7.WLeafQ2B: pair loop and lane sums of the fact-per-Nat checker (LEAN_WLEAFQ2, 2026-12-26)
-/

namespace Delta5.N7acc.Q
open Delta5.N7acc

/-- semantic decoding of a packed row (lane `l` holds `a_l + 2^BE`), `L` lanes -/
def decRow (p : Par) (f : ℕ) : List ℤ := (List.range p.L).map fun l => (dg (2 ^ p.W) f l : ℤ) - (p.beta : ℤ)

lemma length_decRow (p : Par) (f : ℕ) : (decRow p f).length = p.L := by simp [decRow]

lemma cf_decRow (p : Par) (f l : ℕ) (hl : l < p.L) : cf (decRow p f) l = (dg (2 ^ p.W) f l : ℤ) - (p.beta : ℤ) := by
  simp [cf, decRow, List.getD_eq_getElem?_getD, hl]

/-- digit (row slot) `i` of the table -/
def dgT (p : Par) (T i : ℕ) : ℕ := dg p.X T i

/-- row of slot `i`: the decoded row if the extra lane is 1, the zero row otherwise -/
def rowAt (p : Par) (T i : ℕ) : List ℤ := if dg (2 ^ p.W) (dgT p T i) p.L = 1 then decRow p (dgT p T i) else []

/-- every slot is empty or a well-formed row (extra lane 1, lanes `< 2^(BE+1)`) -/
def ValidT (p : Par) (T : ℕ) : Prop :=
  ∀ i, dgT p T i = 0 ∨ (dg (2 ^ p.W) (dgT p T i) p.L = 1 ∧ ∀ l < p.L, dg (2 ^ p.W) (dgT p T i) l < 2 ^ (p.BE + 1))

def CellT (p : Par) (T : ℕ) (x : ℕ → ℝ) : Prop :=
  ∀ i, dg (2 ^ p.W) (dgT p T i) p.L = 1 → 0 ≤ evalRow (p.L - 1) (decRow p (dgT p T i)) x

/-- the pairs `(row slot, multiplier)` packed in `F` -/
def prs (p : Par) : ℕ → ℕ → List (ℕ × ℕ)
  | 0, _ => []
  | n + 1, F => (Nat.mod (Nat.mod F p.PM) p.IM, Nat.shiftRight (Nat.mod F p.PM) p.IB) :: prs p n (Nat.shiftRight F p.PB)

def plq (p : Par) (T : ℕ) : ℕ → ℕ → ℕ → ℕ := fun nn =>
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun _ q => q)
    (fun _ ih F q =>
      ih (Nat.shiftRight F p.PB)
        (Nat.add q (Nat.mul (Nat.shiftRight (Nat.mod F p.PM) p.IB)
          (Nat.mod (Nat.shiftRight T (Nat.mul (Nat.mod (Nat.mod F p.PM) p.IM) p.RS)) p.X)))) nn

lemma pairLoopQ_eq (p : Par) (T nn F : ℕ) : pairLoopQ p T nn F = plq p T nn F 0 := rfl

lemma plq_eq (p : Par) (T : ℕ) : ∀ (n F q : ℕ), plq p T n F q =
    q + ((prs p n F).map fun r => r.2 * (Nat.mod (Nat.shiftRight T (Nat.mul r.1 p.RS)) p.X)).sum := by
  intro n
  induction n with
  | zero => intro F q; simp [plq, prs]
  | succ n ih =>
    intro F q
    have : plq p T (n + 1) F q = plq p T n (Nat.shiftRight F p.PB)
        (Nat.add q (Nat.mul (Nat.shiftRight (Nat.mod F p.PM) p.IB)
          (Nat.mod (Nat.shiftRight T (Nat.mul (Nat.mod (Nat.mod F p.PM) p.IM) p.RS)) p.X))) := rfl
    rw [this, ih]
    simp only [prs, List.map_cons, List.sum_cons, Nat.add_eq, Nat.mul_eq]
    ring

end Delta5.N7acc.Q
