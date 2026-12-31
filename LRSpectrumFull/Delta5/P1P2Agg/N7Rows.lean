import LRSpectrumFull.Delta5.P1P2Agg.Hyp
import LRSpectrumFull.Delta5.Plan.All.Written.L22.ClosingL22

/-!
# P1P2Agg.N7Rows: how `N7_of_hyps_L22` gains `HypTbl` (P1P2_AGG, 2026-12-29; WRITTEN, NOT COMPILED, sorry-free)

`N7_of_hyps_L22` (Written/L22/ClosingL22) has eight hypotheses and NO `HypTbl`; its `hP2 : HypP2` is the bare `∀ b ∈ p2Boxes, b.node`.
The Gen6 piece theorems are conditional on `TblOK tblL5`, so once `hP2` is supplied from them the table enters as one extra hypothesis, and
`hBand_of_plan` (Delta5.P3, N7/P3/Final.lean) takes the SAME `hT : HypTbl`.  `N7_of_hyps_L22_rows` below is the resulting statement.
-/

open CoveringAtInfinity Delta5.Plan.All Delta5.K6.Bridge

namespace Delta5.WrittenT
open Delta5.Written

/-- rows for P1 and P2, the table once, `hBand` still a hypothesis -/
theorem N7_of_hyps_L22_rows (hK5 : HypK5) (hSt6 : HypSt6L26) (hSt7 : HypSt7R) (hL22 : HypStL22)
    (hAcc : HypAcc) (hP1 : ∀ i, P1Row i) (hT : HypTbl) (hP2 : ∀ i, P2Row i) (hBand : HypBand) :
    riffordN 7 = 2 :=
  N7_of_hyps_L22 hK5 hSt6 hSt7 hL22 hAcc (hP1_of_rows hP1) (hP2_of_rows hT hP2) hBand

end Delta5.WrittenT

#print axioms Delta5.Written.hP1_of_rows
#print axioms Delta5.Written.hP2_of_rows
#print axioms Delta5.WrittenT.N7_of_hyps_L22_rows
