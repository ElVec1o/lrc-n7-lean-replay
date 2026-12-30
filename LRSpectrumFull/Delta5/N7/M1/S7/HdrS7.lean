import Mathlib
import LRSpectrumFull.Delta5.N7.M1.M1D

/-!
# Header of the statement St(6; L22s7) for the cluster replay (SPLIT_S7, Sonnet 5.5, 2026-12-31)

Hand-written (not generated).  Same 13 cascade lists as `hdrSt6` (S7_CERT/run_S7/hdr.txt lists 0..12), windows of
`winsOf L22s7`, L22s7 = [(2,-1),(2,0),(3,-1),(3,0),(4,-1),(4,0),(5,0)]: entry (j,kappa) is the window (j, 9 kappa + 1, 9 kappa + 8).
Used by m23gen with `--hdr hdrS7 --hdrok hdrOK_S7 --hdrmod LRSpectrumFull.Delta5.N7.M1.S7.HdrS7`.
-/

namespace Delta5.N7acc

def hdrS7 : Hdr :=
  { nv := 10, n := 6, sc := 9, unit := false,
    wins := [(2, -8, -1), (2, 1, 8), (3, -8, -1), (3, 1, 8), (4, -8, -1), (4, 1, 8), (5, 1, 8)],
    lists := [(5, [(1, 0), (2, 0), (3, 0), (5, 0)]), (5, [(1, 0), (2, 0), (4, 0), (5, 0)]), (5, [(2, 0), (3, 0), (4, 0), (5, 0)]), (4, [(1, 0), (2, 0)]), (4, [(1, 0), (3, 0)]), (4, [(2, 0), (3, 0)]), (4, [(1, 0), (2, 0), (3, 0)]), (5, [(2, 0), (3, 0), (4, -1), (5, -2)]), (5, [(2, 0), (3, 0), (4, -1), (5, -1)]), (5, [(2, 0), (3, 0), (4, 0), (5, -1)]), (5, [(1, 0), (2, 0), (3, 0), (4, -1), (5, -3)]), (5, [(1, 0), (2, 0), (3, 0), (4, -1), (5, -2)]), (5, [(1, 0), (2, 0), (3, 0), (4, -2), (5, -4)])] }

theorem hdrS7_lists_eq : hdrS7.lists = hdrSt6.lists := by decide +kernel

end Delta5.N7acc

namespace Delta5.N7acc.M1

theorem hdrOK_S7 : HdrOK hdrS7 := by unfold hdrS7; decide

end Delta5.N7acc.M1
