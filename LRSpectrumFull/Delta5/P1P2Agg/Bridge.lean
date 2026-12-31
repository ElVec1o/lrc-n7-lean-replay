import LRSpectrumFull.Delta5.Plan.All.Written.Boxes
import LRSpectrumFull.Delta5.K6.Frame
import LRSpectrumFull.Delta5.K6.Fast.NA
import LRSpectrumFull.Delta5.K6.Fast3.PQTable

/-!
# P1P2Agg.Bridge: from the numeral states of the K6 piece theorems to the rational boxes (P1P2_AGG, Sonnet 5.5, 2026-12-29)

WRITTEN, NOT COMPILED, `sorry`-free.  Every proof below is "sorry-free but uncompiled".  Depends only on `Written.Boxes`, `K6.Frame`,
`K6.Fast.NA`, `K6.Fast3.PQTable` (all four have oleans in the dev tree), NOT on `Written.Hyp`.

Facts read from the CI generator (`k6conv2.rs`, `run()` and `emit_chunk`) and reproduced by `gen_agg.py` (224 of 224 `stmt_sha16` of `CI_K6/ledger_all.tsv`):
* the root state of a P1 piece (box with bounded `z_3 in [a3, c]`) is `NSt.node [(z1), (z2), (a3, c)] (.ub a3)`: THREE coordinate pairs and the
  base `.ub a3`, NOT the two pairs plus `.bd a3 c` of `Box3.node`.  `nodeSem3_to_box` bridges this (it needs monotonicity: `z 3 >= z 2 >= a3`);
* the root state of a P2 piece (`z_3 in [a3, inf)`) is `NSt.node [(z1), (z2)] (.ub a3)`, the same as `Box3.node` (`Gen6/P2b0_final` is box 0 of `p2Boxes`);
* the numerals are `q * 2^100` (`scaled_u`), so a box is representable iff every coordinate is `>= 0` and `q * 2^100` is an integer (`DYp`).
-/

open CoveringAtInfinity Delta5.K6 Delta5.K6.Fast

namespace Delta5.Written

/-- the scaled natural of a rational coordinate (`scaled_u` of the generator) -/
def scN (q : ℚ) : ℕ := (q * (SC : ℚ)).num.toNat

/-- the coordinate is representable: nonnegative with `q * 2^100` an integer -/
def dyQ (q : ℚ) : Bool := decide (0 ≤ q) && decide ((q * (SC : ℚ)).den = 1)

theorem dyQ_iff {q : ℚ} : dyQ q = true ↔ 0 ≤ q ∧ (q * (SC : ℚ)).den = 1 := by
  simp [dyQ]

/-- `tq (scN q) = q` for a representable coordinate -/
theorem tq_scN {q : ℚ} (h : dyQ q = true) : tq (scN q) = q := by
  obtain ⟨h0, hd⟩ := dyQ_iff.1 h
  have hnum : (((q * (SC : ℚ)).num : ℤ) : ℚ) = q * (SC : ℚ) := by
    have e := Rat.num_div_den (q * (SC : ℚ))
    rw [hd] at e
    simpa using e
  have hnn : 0 ≤ (q * (SC : ℚ)).num :=
    Rat.num_nonneg.2 (mul_nonneg h0 (le_of_lt SC_posQ))
  have hz : (((q * (SC : ℚ)).num.toNat : ℕ) : ℤ) = (q * (SC : ℚ)).num := Int.toNat_of_nonneg hnn
  have hcast : (((q * (SC : ℚ)).num.toNat : ℕ) : ℚ) = (q * (SC : ℚ)) := by
    calc (((q * (SC : ℚ)).num.toNat : ℕ) : ℚ)
        = ((((q * (SC : ℚ)).num.toNat : ℕ) : ℤ) : ℚ) := (Int.cast_natCast _).symm
      _ = (((q * (SC : ℚ)).num : ℤ) : ℚ) := by rw [hz]
      _ = q * (SC : ℚ) := hnum
  unfold tq scN
  rw [hcast]
  first
  | exact mul_div_cancel_right₀ q (ne_of_gt SC_posQ)
  | (have := SC_posQ; field_simp)

def dyO : Option ℚ → Bool
  | none => true
  | some c => dyQ c

/-- all coordinates of a box are representable -/
def Box3.DYp (b : Box3) : Prop :=
  dyQ b.a1 = true ∧ dyQ b.b1 = true ∧ dyQ b.a2 = true ∧ dyQ b.b2 = true ∧ dyQ b.a3 = true ∧ dyO b.b3 = true

instance (b : Box3) : Decidable b.DYp := by unfold Box3.DYp; infer_instance

/-- the root state the CI piece generator emits for the box (3 pairs when `z_3` is bounded, 2 pairs when `z_3 = inf`) -/
def Box3.nstC (b : Box3) : NSt :=
  match b.b3 with
  | none => NSt.node [(scN b.a1, scN b.b1), (scN b.a2, scN b.b2)] (.ub (scN b.a3))
  | some c => NSt.node [(scN b.a1, scN b.b1), (scN b.a2, scN b.b2), (scN b.a3, scN c)] (.ub (scN b.a3))

/-- same as `Delta5.Written.Box3.base` / `Box3.node` of `Written.Hyp` (definitionally equal, `rfl`; restated here to avoid importing `Hyp`) -/
def Box3.baseK (b : Box3) : Base :=
  match b.b3 with
  | none => Base.ub b.a3
  | some c => Base.bd b.a3 c

def Box3.nodeK (b : Box3) : Prop :=
  NodeSem [(b.a1, b.b1), (b.a2, b.b2)] b.baseK

/-- the 3-pair `.ub` form implies the 2-pair `.bd` form (monotonicity gives `z 3 >= z 2 >= a3`) -/
theorem nodeSem3_to_box (a1 b1 a2 b2 a3 b3 : ℚ)
    (h : NodeSem [(a1, b1), (a2, b2), (a3, b3)] (Base.ub a3)) :
    NodeSem [(a1, b1), (a2, b2)] (Base.bd a3 b3) := by
  intro z hm hz hb hok
  have hb' : ((a1 : ℝ) ≤ z 0 ∧ z 0 ≤ (b1 : ℝ)) ∧ ((a2 : ℝ) ≤ z 1 ∧ z 1 ≤ (b2 : ℝ)) ∧ True := hb
  have hok' : (a3 : ℝ) ≤ z 2 ∧ z 2 ≤ (b3 : ℝ) := hok
  have hin : ((a1 : ℝ) ≤ z 0 ∧ z 0 ≤ (b1 : ℝ)) ∧ ((a2 : ℝ) ≤ z 1 ∧ z 1 ≤ (b2 : ℝ)) ∧
      ((a3 : ℝ) ≤ z 2 ∧ z 2 ≤ (b3 : ℝ)) ∧ True := ⟨hb'.1, hb'.2.1, hok', trivial⟩
  have h3 : (a3 : ℝ) ≤ z 3 := le_trans hok'.1 (hm (by norm_num : 2 ≤ 3))
  exact h z hm hz hin h3

/-- **the bridge lemma.**  The kernel-checked statement `KSem (toK (nstC b))` (what the CI final theorem says, with the premise-free P1 frame or after
discharging `TblOK` for P2) gives the box statement.  Per box only the decidable side condition `b.DYp` is needed (one `decide +kernel` per list). -/
theorem Box3.nodeK_of_nstC (b : Box3) (hd : b.DYp) (h : KSem (toK b.nstC)) : b.nodeK := by
  obtain ⟨a1, b1, a2, b2, a3, b3⟩ := b
  obtain ⟨d1, d2, d3, d4, d5, d6⟩ := hd
  cases b3 with
  | none =>
    have e : toK (Box3.nstC ⟨a1, b1, a2, b2, a3, none⟩) = KSt.node [(a1, b1), (a2, b2)] (Base.ub a3) := by
      show KSt.node ([(scN a1, scN b1), (scN a2, scN b2)].map bq) (toBase (.ub (scN a3))) = _
      simp only [List.map_cons, List.map_nil, bq, toBase, tq_scN d1, tq_scN d2, tq_scN d3, tq_scN d4, tq_scN d5]
    rw [e] at h
    exact h
  | some c =>
    have d6' : dyQ c = true := d6
    have e : toK (Box3.nstC ⟨a1, b1, a2, b2, a3, some c⟩) =
        KSt.node [(a1, b1), (a2, b2), (a3, c)] (Base.ub a3) := by
      show KSt.node ([(scN a1, scN b1), (scN a2, scN b2), (scN a3, scN c)].map bq) (toBase (.ub (scN a3))) = _
      simp only [List.map_cons, List.map_nil, bq, toBase, tq_scN d1, tq_scN d2, tq_scN d3, tq_scN d4, tq_scN d5, tq_scN d6']
    rw [e] at h
    exact nodeSem3_to_box a1 b1 a2 b2 a3 c h

/-- list form -/
theorem nodeK_all_of_nst (L : List Box3) (hd : ∀ b ∈ L, b.DYp) (hn : ∀ b ∈ L, KSem (toK b.nstC)) :
    ∀ b ∈ L, b.nodeK :=
  fun b hb => Box3.nodeK_of_nstC b (hd b hb) (hn b hb)

end Delta5.Written
