import Mathlib
import LRSpectrumFull.Delta5.N7.WLeaf

/-! Header of the K=7 statement St7R(S7) (K7_GATE, from S7_TEST/run_s7full/hdr.txt): n = 7, nv = 12, scale 9, phase frame (unit = false). -/

namespace Delta5.N7acc

def hdrSt7R : Hdr :=
  { nv := 12, n := 7, sc := 9, unit := false,
    wins := [(1, 1, 8), (2, 1, 8), (3, 1, 8), (4, 1, 8), (5, -17, -10), (6, -35, -28), (1, 10, 17), (2, 10, 17), (3, 10, 17), (2, -8, -1), (3, -8, -1), (4, -8, -1), (7, -53, -46)],
    lists := [(5, [(1, 0), (2, 0), (3, 0), (5, 0)]), (5, [(1, 0), (2, 0), (4, 0), (5, 0)]), (5, [(2, 0), (3, 0), (4, 0), (5, 0)]), (4, [(1, 0), (2, 0)]), (4, [(1, 0), (3, 0)]), (4, [(2, 0), (3, 0)]), (4, [(1, 0), (2, 0), (3, 0)])] }

end Delta5.N7acc
