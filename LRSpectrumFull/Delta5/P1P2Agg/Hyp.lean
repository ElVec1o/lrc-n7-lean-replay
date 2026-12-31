import LRSpectrumFull.Delta5.P1P2Agg.Data
import LRSpectrumFull.Delta5.Plan.All.Written.Hyp

/-!
# P1P2Agg.Hyp: `HypP1` and `HypP2` from per-row statements (P1P2_AGG, 2026-12-29; WRITTEN, NOT COMPILED, sorry-free)

Stage B: needs the olean closure of `Written.Hyp` (K5.Assembly, K6.Fast3.ST5Bridge, ... are NOT built in the local tree; CI clean-copy build).
`HypTbl` is a premise of the P2 aggregate only.  The P1 frame (Gen5, `PSem R := KSem (toK (decSt R))`) has no table premise.
-/

open CoveringAtInfinity Delta5.K6 Delta5.K6.Fast

namespace Delta5.Written

theorem Box3.node_eq_nodeK (b : Box3) : b.node = b.nodeK := rfl

/-- **hP1 from the 224 piece statements.**  NO `HypTbl` needed (the P1 pieces carry none). -/
theorem hP1_of_stmts (h : ∀ n ∈ p1Nst, KSem (toK n)) : HypP1 :=
  by intro b hb; exact p1_nodeK_of_stmts h b hb

theorem hP1_of_rows (h : ∀ i, P1Row i) : HypP1 := hP1_of_stmts (p1_stmts_of_rows h)

/-- same, taking `HypTbl` explicitly as the brief asked (the premise is unused; for a regenerated P1 frame whose pieces WOULD be conditional). -/
theorem hP1_of_rows_cond (hT : HypTbl) (h : ∀ n ∈ p1Nst, HypTbl → KSem (toK n)) : HypP1 :=
  hP1_of_stmts (fun n hn => h n hn hT)

/-- **hP2 from the 32 piece statements (each `TblOK tblL5 → KSem ..`, as `Gen6/P2b0_final.final_3301`).** -/
theorem hP2_of_stmts (hT : HypTbl) (h : ∀ n ∈ p2Nst, HypTbl → KSem (toK n)) : HypP2 :=
  by intro b hb; exact p2_nodeK_of_stmts hT h b hb

theorem hP2_of_rows (hT : HypTbl) (h : ∀ i, P2Row i) : HypP2 :=
  hP2_of_stmts hT (p2_stmts_of_rows h)

end Delta5.Written
