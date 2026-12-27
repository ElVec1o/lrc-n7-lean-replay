import LRSpectrumFull.Delta5.K6.Fast3.PQTable
import LRSpectrumFull.Delta5.K6.Bridge.Zone
import LRSpectrumFull.Delta5.Plan.All.Written.Boxes

/-!
# N7.P3.TileNode: the TILE boxes of the P3 plan, their node statement, and the bridge from a replay `final_*` theorem
(LEAN_P3, 2026-12-27; WRITTEN, NOT COMPILED)

A TILE box is `z_1 ∈ [n1, n2]/2^100`, `z_2 ∈ [n3, n4]/2^100`, `z_3 ∈ [z_2lo, ∞)` with `z_3`-base `n3` (`tileOfN`).  The replay pipeline
(`hk6v | k6conv2`, prefix `P3T_<id>`, see `ROUND7/LEAN_P3/gen/p3_piece.sh`) produces a module with
`final_<root> : TblOK tblL5 → KSem (toK (NSt.node [(n1,n2),(n3,n4)] (.ub n3)))`.
`tile_node_of_final` turns that into `tileNode (tileOfN n1 n2 n3 n4)` by definitional unfolding: the numerals of the plan and of the
generated statement must coincide, or the generated bridge module does not typecheck (no silent mismatch is possible).
`tileCov_of_node` is the covering consequence (the proof of `Written.AssemblyT.box_cov`, for the base `.ub a3`).
-/

open CoveringAtInfinity Delta5.Plan.All Delta5.K6.Bridge

namespace Delta5.P3
open Delta5.Written

/-- the box of a TILE with numerals `n1 n2 n3 n4` (`z_3`-base = `z_2` lower end) -/
def tileOfN (n1 n2 n3 n4 : ℕ) : Box3 :=
  ⟨Delta5.K6.Fast.tq n1, Delta5.K6.Fast.tq n2, Delta5.K6.Fast.tq n3, Delta5.K6.Fast.tq n4,
    Delta5.K6.Fast.tq n3, none⟩

/-- the semantic statement of a TILE: the K6 node with two boxes and the base `[a3, ∞)` for `z_3` -/
def tileNode (b : Box3) : Prop :=
  Delta5.K6.NodeSem [(b.a1, b.b1), (b.a2, b.b2)] (Delta5.K6.Base.ub b.a3)

/-- the bridge: what a replayed `final_*` theorem proves is `tileNode` of the box with the same numerals -/
theorem tile_node_of_final (n1 n2 n3 n4 : ℕ)
    (h : Delta5.K6.KSem (Delta5.K6.Fast.toK
      (Delta5.K6.Fast.NSt.node [(n1, n2), (n3, n4)] (Delta5.K6.Fast.NBase.ub n3)))) :
    tileNode (tileOfN n1 n2 n3 n4) := by
  first
  | exact h
  | (unfold tileNode tileOfN; simpa [Delta5.K6.KSem, Delta5.K6.Fast.toK, Delta5.K6.Fast.toBase, Delta5.K6.Fast.bq] using h)

/-- a closed box with `z_3 ≥ a3` is covered when its node is certified -/
def TileCov (b : Box3) : Prop :=
  ∀ w : Fin 7 → ℝ, Monotone w → (∀ i, 1 ≤ w i) → (b.a1 : ℝ) ≤ w 0 → w 0 ≤ (b.b1 : ℝ) →
    (b.a2 : ℝ) ≤ w 1 → w 1 ≤ (b.b2 : ℝ) → (b.a3 : ℝ) ≤ w 2 → Covered 2 (delta 7) w

theorem tileCov_of_node {b : Box3} (hb : tileNode b) : TileCov b := by
  intro w hm hw h1 h2 h3 h4 h5
  have e : ext w 2 = w 2 := by
    first
    | exact ext_of_lt w (by norm_num)
    | simpa using ext_of_lt w (show 2 < 7 by norm_num)
  refine nodeSem_covered hb hm hw ?_ ?_
  · simp only [Delta5.K6.InB, ext_zero, zero_add, ext_one, and_true]
    exact ⟨⟨h1, h2⟩, h3, h4⟩
  · show (Delta5.K6.Base.ub b.a3).ok (ext w 2)
    rw [e]; exact h5

end Delta5.P3
