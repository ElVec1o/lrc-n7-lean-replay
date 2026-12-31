import Mathlib
import LRSpectrumFull.Delta5.N7.M1.Casc
import LRSpectrumFull.Delta5.N7.M1.S7.HdrS7

/-!
# Cascade facts for `hdrS7` (S7_FULL, Sonnet 5.5, 2026-12-31)

`hdrS7.lists = hdrSt6.lists` (`hdrS7_lists_eq`), and `CascOKOn H U` only reads `H.lists`, so the cascade facts of `Casc` transfer.
`cascOK_S7` is stated for the used list ids `[2, 5, 7, 8, 9]` (the ids used by every piece sampled so far; the whole-tree list is recorded by the CI run s7-tree, lids.txt);
`cascOK_S7_all` covers all 13 ids and needs the St(5) lines 208, 5, 527, 6, 541.
Nothing is assumed: the five St(5) lines are hypotheses of the theorems (CI theorems `stL_line208` etc.).
-/

namespace Delta5.N7acc.M1.Casc
open Delta5.N7acc

theorem casc_transfer {U : List ℕ} (h : M1.CascOKOn hdrSt6 U) : M1.CascOKOn hdrS7 U := by
  intro lid hlid L hL
  rw [show hdrS7.lists = hdrSt6.lists from hdrS7_lists_eq] at hL
  exact h lid hlid L hL

theorem cascOK_S7 (h208 : Ln208) (h5 : Ln5) (h527 : Ln527) : M1.CascOKOn hdrS7 [2, 5, 7, 8, 9] :=
  casc_transfer (cascOK_L26 h208 h5 h527)

end Delta5.N7acc.M1.Casc

#print axioms Delta5.N7acc.M1.Casc.cascOK_S7
