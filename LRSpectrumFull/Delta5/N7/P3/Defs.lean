import LRSpectrumFull.Delta5.Plan.All.Written.ULow
import LRSpectrumFull.Delta5.Plan.All.Written.Boxes

/-!
# N7.P3.Defs: the eight lists of the P3 plan, reflections, and the hypotheses on `St` (LEAN_P3, 2026-12-27; WRITTEN, NOT COMPILED)

Source plan: `ROUND7/P3_TILER/plans/A_pr3.plan` (scenario A).  NO `sorry`, no `native_decide`.

* `ListId` names the 8 lists of the plan's `LIST` table; `listOf` is their meaning.  The reflected lists are `refl` of the base lists
  (`(j, κ) ↦ (j, -κ-1)`), so `st_refl` (Written.ULow, compiled) gives their `St` statement from the base list.
* `P3Lists` bundles the four hypotheses on `St` the plan uses:
  `St 6 L26` (HypSt6L26), `St 6 S7` (derived from the certified `St7R S7` in `S7Lift.lean`), `St 6 P12345`, `St 6 F12356`
  (the two new lists; discharged later by the WLeafQ3C replay modules `WLeafP3*`, NOT here).
-/

namespace Delta5.P3

/-- the lists of the plan's `LIST` table -/
inductive ListId
  | l26 | l26r | s7 | s7r | p12345 | p12345r | f12356 | f12356r
  deriving DecidableEq

/-- `{1,2,3,4,5} × {0}` -/
def P12345 : List (ℕ × ℤ) := [(1, 0), (2, 0), (3, 0), (4, 0), (5, 0)]

/-- `{1,2,3,5,6} × {0}` -/
def F12356 : List (ℕ × ℤ) := [(1, 0), (2, 0), (3, 0), (5, 0), (6, 0)]

/-- the reflected list `(j, κ) ↦ (j, -κ-1)` (same lambda as `Delta5.Written.st_refl`) -/
def refl (l : List (ℕ × ℤ)) : List (ℕ × ℤ) := l.map fun e => (e.1, -e.2 - 1)

def listOf : ListId → List (ℕ × ℤ)
  | .l26 => Delta5.K7.L26
  | .l26r => refl Delta5.K7.L26
  | .s7 => Delta5.K7.S7
  | .s7r => refl Delta5.K7.S7
  | .p12345 => P12345
  | .p12345r => refl P12345
  | .f12356 => F12356
  | .f12356r => refl F12356

/-! ## the list table of the plan, spelled out (checked against the `LIST` lines by `gen/gen_p3.py`) -/

theorem tbl_l26 : listOf .l26 = [(2, 0), (3, 0), (4, 0), (5, 0), (6, 0)] := by decide
theorem tbl_l26r : listOf .l26r = [(2, -1), (3, -1), (4, -1), (5, -1), (6, -1)] := by decide
theorem tbl_s7 : listOf .s7 = [(1, 0), (2, 0), (3, 0), (4, 0), (5, -2), (6, -4), (1, 1), (2, 1), (3, 1), (2, -1), (3, -1),
    (4, -1), (7, -6)] := by decide
theorem tbl_s7r : listOf .s7r = [(1, -1), (2, -1), (3, -1), (4, -1), (5, 1), (6, 3), (1, -2), (2, -2), (3, -2), (2, 0),
    (3, 0), (4, 0), (7, 5)] := by decide
theorem tbl_p12345 : listOf .p12345 = [(1, 0), (2, 0), (3, 0), (4, 0), (5, 0)] := by decide
theorem tbl_p12345r : listOf .p12345r = [(1, -1), (2, -1), (3, -1), (4, -1), (5, -1)] := by decide
theorem tbl_f12356 : listOf .f12356 = [(1, 0), (2, 0), (3, 0), (5, 0), (6, 0)] := by decide
theorem tbl_f12356r : listOf .f12356r = [(1, -1), (2, -1), (3, -1), (5, -1), (6, -1)] := by decide

/-- the four hypotheses on `St` used by the P3 plan -/
structure P3Lists : Prop where
  hL : Delta5.K7.St 6 Delta5.K7.L26
  hS : Delta5.K7.St 6 Delta5.K7.S7
  hA : Delta5.K7.St 6 P12345
  hF : Delta5.K7.St 6 F12356

/-- the reflection lemma: every list of the table satisfies `St 6` (reflections by `st_refl`, `t ↦ -t`) -/
theorem st_listOf (Lt : P3Lists) : ∀ i : ListId, Delta5.K7.St 6 (listOf i)
  | .l26 => Lt.hL
  | .l26r => Delta5.Written.st_refl Lt.hL
  | .s7 => Lt.hS
  | .s7r => Delta5.Written.st_refl Lt.hS
  | .p12345 => Lt.hA
  | .p12345r => Delta5.Written.st_refl Lt.hA
  | .f12356 => Lt.hF
  | .f12356r => Delta5.Written.st_refl Lt.hF

end Delta5.P3
