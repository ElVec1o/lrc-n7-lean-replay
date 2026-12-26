import LRSpectrumFull.Delta5.K5.Assembly
import LRSpectrumFull.Delta5.K6.Bridge.Zone
import LRSpectrumFull.Delta5.K6.Bridge.LeavesX
import LRSpectrumFull.Delta5.K6.Fast3.PQTable
import LRSpectrumFull.Delta5.K6.Fast3.ST5Bridge
import LRSpectrumFull.Delta5.Plan.All.Written.PU
import LRSpectrumFull.Delta5.Plan.All.Written.Boxes

/-!
# Written.Hyp: the exact statements of every external hypothesis of `N_7 = 2` (WRITTEN, NOT COMPILED)

(LEAN_WRITTEN, Sonnet 5.5, 2026-12-26.  NO `sorry` in this file: every item is a named `Prop` (a hypothesis of
`Assembly.lean`), a definition, or a re-export of an EXISTING Lean theorem.)

Index (each docstring says where the paper proof is and what Lean evidence exists, as read from the notes on 2026-12-26;
nothing here was re-verified by running Lean):

| name | statement | status |
|---|---|---|
| `HypSt6L26` | `St 6 L26` | EXACT certificate (SMALL_FIXES_2, 3.7M nodes, hash 3724fe1738ec7688); NO Lean replay |
| `HypSt7R` | `St7R S7` | certificate in progress (K7_CLOSE: f64 engine + exact checker `chk10`, 1 of 113 items done); NO Lean replay |
| `HypStR17/29/65` | `St 6 R_K` | NOT certified, truth undecided (f64 engine runs, annealers); R_65 enriched since `St 6 C_65` is FALSE |
| `HypTbl` | `TblOK tblL5` (564 St(5) lines) | proved only for ~11 lines (`pins10_proved`, `st5_small`); rest owed (K5_PHASE, LEAN_STLOAD) |
| `HypAcc` | accepted K6_REGION cells | EXACT-checked cells; Lean replay (CI_K6) partly done |
| `HypP1`, `HypP2` | 224 + 32 boxes of P1, P2 | EXACT ledger; Lean pieces `Fast3/Gen6/*` for 1 piece; CI_K6 runs |
| `HypBand` | strip `16 ≤ z_2 < 320` (P3 band) | OPEN: FABLE_P3 found no feasible plan (about 2,600 CPU-h by tiler) |
| `HypK5` | `AllSlabs5` (K = 5) | box theorems and PF data: LEAN_K5B/LEAN_PF16/LEAN_PF32_CHUNK, partial |
| `wowb_thm1`, `wowb_cor3` | sharp free constants `44/63`, `102/63` | PROVED in Lean (`freeF3`, `freeF4`): NOT hypotheses any more |
| `HypGapN` | `N_3 = N_4 = N_5 = N_6 = 2` | NOT used by `Assembly.lean`; paper-level input of the gap rules |
-/

open CoveringAtInfinity Delta5.Plan.All

namespace Delta5.Written

/-! ## 1. the K = 6/7 list statements -/

/-- `St(6; {2..6} × {0})` at level `1/9` (Lemma U's list).  Paper proof: none (a finite certificate): the exact checker
`n7check9` (SMALL_FIXES_2, pin `St(6;{2..6}x0)`, D = 9, `SH 3724fe1738ec7688`, 3.7M nodes, N7_CHECKER_v3, referee-confirmed
by LEMMAS_REF section 3 only as an annealer sanity run: min margin 0.1227).  Lean evidence: none for this list (K5 has the St(5) loaders
`K5/StFast`, the St(6) format is the same walker but no `L26` data module exists). -/
def HypSt6L26 : Prop := Delta5.K7.St 6 Delta5.K7.L26

/-- `St7R S7`: the K = 7 certificate, restricted to `v_1 = z_2/z_1 ≤ 59/5` (the certified header row `531 x_1 ≥ 45`).
Paper proof: K7_CLOSE (checker `chk10`, 20,000-node seed PASS, 112 of 113 split items still running).  No Lean replay: the phase-frame
leaf has no Lean checker (K7_CLOSE/REPORT section 4). -/
def HypSt7R : Prop := Delta5.K7.St7R Delta5.K7.S7

/-- `St(6; R_17)`.  Paper: PU_PRIME/PROOFS.md variant U'' (the list of 40 entries is `Written.R17`).  TRUTH NOT DECIDED. -/
def HypStR17 : Prop := Delta5.K7.St 6 R17

/-- `St(6; R_29)` (56 entries).  TRUTH NOT DECIDED. -/
def HypStR29 : Prop := Delta5.K7.St 6 R29

/-- `St(6; R_65)` (172 entries, 20 of them dilation 5).  TRUTH NOT DECIDED (the plain `C_65` is FALSE by an exact witness,
K6_P3/c65_counterexample.txt; from the same start `R_65` keeps local margin 0.184). -/
def HypStR65 : Prop := Delta5.K7.St 6 R65

/-! ## 2. the St(5) table of the P and Q leaves -/

/-- `TblOK tblL5`: all 564 lines of `l5_ext.txt` (`Fast3/PQTable.lean`) are true `St(5)` statements at level `1/9`.
Paper proof: PHASE_FABLE PROOFS (523 pinned lines) + K5_PHASE additions.  Lean evidence: `Delta5.Plan.K5.pins10_proved` (the ten
four-runner lists, from the kernel-verified `st_L1a..d`, `st_W1..6`), `st5_small` (one five-runner list); every other line
needs `st5_of_data` with a loaded bundle (`K5/StFast`, `Fast3/ST5Bridge.stL_iff_stD` converts `StD 9 4` to `StL`).  The K = 5 route uses
the same St(5) pins (`PF32.pins`), so closing them serves both cases. -/
def HypTbl : Prop := Delta5.K6.Fast3.TblOK Delta5.K6.Fast3.tblL5

/-! ## 3. the K = 6 zone ledger -/

/-- the leftover pieces of the old K6_REGION policy, exactly the 12 `UNCOVERED` rows of `K6_ZONE_PLAN/zsub_result.txt`
(half-open boxes `z_1 [a,b) z_2 [c,d) z_3 [e,f)`; the last piece has `z_2, z_3 ≥ 16`).  The rows with `z_2 < 16` are inside
P1 (`z_1 < 5`, `z_2 < 14`) or P2 (`z_2 ∈ [14, 16)`); the last row is P3. -/
def leftover (w : Fin 7 → ℝ) : Prop :=
  (2 ≤ w 0 ∧ w 0 < 5 ∧ 8 ≤ w 1 ∧ w 1 < 9 ∧ 8 ≤ w 2 ∧ w 2 < 32) ∨
  (1 ≤ w 0 ∧ w 0 < 2 ∧ 8 ≤ w 1 ∧ w 1 < 9 ∧ 9 ≤ w 2 ∧ w 2 < 32) ∨
  (1 ≤ w 0 ∧ w 0 < 5 ∧ 9 ≤ w 1 ∧ w 1 < 10 ∧ 9 ≤ w 2 ∧ w 2 < 32) ∨
  (1 ≤ w 0 ∧ w 0 < 5 ∧ 10 ≤ w 1 ∧ w 1 < 11 ∧ 10 ≤ w 2 ∧ w 2 < 32) ∨
  (1 ≤ w 0 ∧ w 0 < 5 ∧ 11 ≤ w 1 ∧ w 1 < 12 ∧ 11 ≤ w 2 ∧ w 2 < 32) ∨
  (1 ≤ w 0 ∧ w 0 < 5 ∧ 12 ≤ w 1 ∧ w 1 < 13 ∧ 12 ≤ w 2 ∧ w 2 < 32) ∨
  (1 ≤ w 0 ∧ w 0 < 5 ∧ 13 ≤ w 1 ∧ w 1 < 14 ∧ 13 ≤ w 2 ∧ w 2 < 32) ∨
  (1 ≤ w 0 ∧ w 0 < 5 ∧ 14 ≤ w 1 ∧ w 1 < 15 ∧ 14 ≤ w 2) ∨
  (5 ≤ w 0 ∧ w 0 < 11 / 2 ∧ 14 ≤ w 1 ∧ w 1 < 15 ∧ 32 ≤ w 2) ∨
  (1 ≤ w 0 ∧ w 0 < 5 ∧ 15 ≤ w 1 ∧ w 1 < 16 ∧ 15 ≤ w 2) ∨
  (5 ≤ w 0 ∧ w 0 < 11 / 2 ∧ 15 ≤ w 1 ∧ w 1 < 16 ∧ 32 ≤ w 2) ∨
  (1 ≤ w 0 ∧ w 0 < 11 / 2 ∧ 16 ≤ w 1 ∧ 16 ≤ w 2)

/-- the old accepted region: `z_1 < 11/2`, `z_2 ≥ 8`, outside the 12 leftover pieces.  Statement: every sorted `w ≥ 1` there is covered.
Paper/engine: K6_REGION cells (policy `c5`, 38,105,764 nodes in the old policy, `ACCEPT-COMPLETE` cells), union recorded in
`zsub_result.txt` (`covered vol` rows; 559,278 point-test universe, 0 violations).  Lean evidence: the Lean K6 frame
(`K6/Fast`, `Fast2`, `Fast3`) proves such cells from a chunk list; the replay of the old region is the CI_K6 work, partial. -/
def HypAcc : Prop :=
  Delta5.K7.CovOn (fun w => w 0 < 11 / 2 ∧ 8 ≤ w 1 ∧ ¬ leftover w)

/-- the semantic statement of one ledger box: the K6 node of its `(z_1, z_2)` boxes with the base `[a3, b3]` or `[a3, ∞)` for `z_3`.
This is exactly what a `Fast3/Gen6/*_final` theorem proves (`KSem (toK (NSt.node [(l1,h1),(l2,h2)] b))`, numerals `x / 2^100`)
once `TblOK tblL5` is supplied; matching the numerals `x / 2^100` with the rational box is one `norm_num` per box. -/
def Box3.base (b : Box3) : Delta5.K6.Base :=
  match b.b3 with
  | none => Delta5.K6.Base.ub b.a3
  | some c => Delta5.K6.Base.bd b.a3 c

def Box3.node (b : Box3) : Prop :=
  Delta5.K6.NodeSem [(b.a1, b.b1), (b.a2, b.b2)] b.base

/-- all 224 boxes of P1 are certified (conditional on `TblOK tblL5`, see `HypTbl`).  Source: K6_P1P2_CHECK (`CHK2 ACCEPT-COMPLETE`,
EXACT checker `hk6vchk`, 256 boxes), Lean pieces `Delta5/K6/Fast3/Gen6` (`P2b0_final` for one P2 piece; the rest is the CI_K6 replay:
run1 PASS for `c1_8/z1p0_b0` and `c4_10/z1p1_b0`, 82,158 nodes, standard axioms). -/
def HypP1 : Prop := ∀ b ∈ p1Boxes, b.node

/-- all 32 boxes of P2 are certified (same source). -/
def HypP2 : Prop := ∀ b ∈ p2Boxes, b.node

/-- the open band of P3: `z_1 < 11/2`, `16 ≤ z_2 < 320`.  NOT closed: FABLE_P3 (54 lists refuted exactly, no small family of
lists), about 2,600 kernel-CPU-hours for the tiler (range 1,500 to 4,700), the best plan found (two new f64-true lists
`{1,2,3,4,5}x0`, `{1,2,3,5,6}x0`) about 1,900 CPU-h.  This is THE open hypothesis of the K = 6 case. -/
def HypBand : Prop :=
  Delta5.K7.CovOn (fun w => w 0 < 11 / 2 ∧ 16 ≤ w 1 ∧ w 1 < 320)

/-! ## 4. the K = 5 data -/

/-- the K = 5 target in the form of `Delta5.Plan.K5.AllSlabs5` (nine slab statements `K5Slab lo hi` for the pairs `[8,9], …, [15,16], [16,32]`
and `K5SlabInf 32`).  `Delta5.Plan.K5.K5_of_slabs : AllSlabs5 → K5Target`, and `K5Target` is `CaseKs 5` by `Iff.rfl` (Plan/K5/Statements.lean).
Discharge route (all Lean, data still owed): `Delta5.Plan.K5.CaseKs5_of_data` (K5/Assembly.lean) from
* `hz`: the seven `BoxStmt (slabCons lo (lo+1))`, `lo = 9..15` (one `Packed.box_hit` each);
* `h89`: the four `[8,9]` boxes split on `z_4` (`z4cons`, `z4inf`);
* `[16,32]`: `PF16.Top.chk` + `piece_sem` + 3,890 group theorems + 587 St(5) pins (LEAN_PF16, data missing);
* `K5SlabInf 32`: `PF32.slabInf32_chunked` from the 33 group theorems (LEAN_PF32_CHUNK; needs `StD 9 4` of `PF32.pins` and `XBoxSem` of `PF32.xs`).
Alternative (not used): `Delta5.N7acc.caseKs5_of_low (St7R S7) (CovOn (w0 < 11/2 ∧ card = 5))`. -/
def HypK5 : Prop := Delta5.Plan.K5.AllSlabs5

/-! ## 5. sharp free-runner constants: PROVED, re-exported -/

/-- WOW_B Theorem 1 (`L_3 = 44/63`): three runners of speed `≥ v`, zero phases, miss a common good time in every closed
interval of length `≥ 44/(63 v)`.  PROVED in Lean: `Delta5.K6.freeF3` (`K6/Leaves.lean`, from `three_free`).  Paper: WOW_B/REPORT.md. -/
theorem wowb_thm1 {v w0 w1 w2 A B : ℝ} (hv : 0 < v) (h0 : v ≤ w0) (h1 : v ≤ w1) (h2 : v ≤ w2)
    (hlen : 44 / 63 ≤ v * (B - A)) :
    ∃ t, A ≤ t ∧ t ≤ B ∧ 1 / 9 ≤ nd (t * w0) ∧ 1 / 9 ≤ nd (t * w1) ∧ 1 / 9 ≤ nd (t * w2) :=
  Delta5.K6.freeF3 hv h0 h1 h2 hlen

/-- WOW_B Corollary 3 (`L_4 ≤ 102/63`): four free runners.  PROVED in Lean: `Delta5.K6.Bridge.freeF4`.  This also replaces
the hypothesis `St(4; {(1,0)})` of the C and R leaves (`LeavesX`: `freeF3` with window length `7/9 ≥ 44/63`). -/
theorem wowb_cor3 {v w0 w1 w2 w3 A B : ℝ} (hv : 0 < v) (h0 : v ≤ w0) (h1 : v ≤ w1) (h2 : v ≤ w2)
    (h3 : v ≤ w3) (hlen : 102 / 63 ≤ v * (B - A)) :
    ∃ t, A ≤ t ∧ t ≤ B ∧ 1 / 9 ≤ nd (t * w0) ∧ 1 / 9 ≤ nd (t * w1) ∧ 1 / 9 ≤ nd (t * w2) ∧
      1 / 9 ≤ nd (t * w3) :=
  Delta5.K6.Bridge.freeF4 hv h0 h1 h2 h3 hlen

/-! ## 6. gap-theorem inputs (paper level) -/

/-- `N_3 = N_4 = N_5 = N_6 = 2` (Rifford's `N_d`).  Used in the PAPER arguments for the ratio caps / gap rules of K6_FABLE
(`z_7 ≥ 8 z_6`, `z_4 > (255/28) z_3 ⇒ covered`, with `L_4 = 102/63`), NOT by any Lean statement of the assembly: the Lean K6 cells
carry no cap rows and the F/C/R leaves use `freeF3/freeF4`.  Lean evidence: `RiffordN5.riffordN_five` and `RiffordN6.Ck.riffordN_six`
(dev tree, standard axioms); `N_3 ≤ 2`, `N_4 ≤ 2` have no Lean theorem of this form (grep 2026-12-26; the lower bounds
`N_d ≥ 2` are `two_le_riffordN` and `NdLe*`). -/
def HypGapN : Prop :=
  riffordN 3 = 2 ∧ riffordN 4 = 2 ∧ riffordN 5 = 2 ∧ riffordN 6 = 2

end Delta5.Written
