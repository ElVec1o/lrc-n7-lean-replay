import LRSpectrumFull.Delta5.N7K4.Walk
import LRSpectrumFull.Delta5.N7K4.FastEq

/-!
# N7K4.FastSem: soundness of the fast packed-stream checker

`Fast.chkP D M H code n = true` (the kernel-evaluated statement of a chunk piece) gives `Sem D M`
from the sound statements of the hole matrices `H`, by `chk_sem` and `Fast.chk_eq`.
-/

namespace Delta5.N7K4.Fast

theorem chkP_sem (D : ℕ) (hD : 3 ≤ D) (M : Mat) (H : List Mat) (code n : ℕ)
    (h : chkP D M H code n = true) (hH : AllSem D H) : Sem D M := by
  unfold chkP at h
  have e := congrFun (congrFun (congrFun (congrFun chk_eq D) M) H) (decode code n)
  rw [e] at h
  exact Delta5.N7K4.chk_sem D hD M H _ h hH

end Delta5.N7K4.Fast
