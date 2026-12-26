import LRSpectrumFull.Delta5.Plan.All.Written.Hyp
import LRSpectrumFull.Delta5.Plan.All.Tiling.Final

/-!
# Written.AssemblyT (Assembly.lean with S1, S2 discharged by Tiling.Final; sorry-free): `riffordN 7 = 2` from CaseLe4 + CaseKs 5 + CaseKs 6 + CaseKs 7 (WRITTEN, NOT COMPILED, sorry marks the unproved statement)

(LEAN_WRITTEN, Sonnet 5.5, 2026-12-26.)

| # | sorry | statement | why unproved |
|---|---|---|---|
| S1 | `Delta5.Written.p1_tiling` | every sorted `w` with `1 ≤ w0 < 5`, `8 ≤ w1 < 16`, `w1 ≤ w2 < 32` lies in one of the 224 boxes `p1Boxes` | ledger fact (K6_P1P2_CHECK, EXACT: 640 elementary cells, no gaps, no overlaps; 100,000 random points re-checked by this seat, 0 misses). Needs a Lean tiling checker over `ℚ`; not written |
| S2 | `Delta5.Written.p2_tiling` | every sorted `w` with `1 ≤ w0 < 11/2`, `14 ≤ w1 < 16`, `w1 ≤ w2` lies in one of the 32 boxes `p2Boxes` | same (32 boxes, `z_3` unbounded) |

Everything else in this file is PROVED in the text below, modulo elaboration (nothing was compiled), from the named hypotheses:

* `h4 : CaseLe4`  (discharged by `Delta5.N7K4.K4_final`, see `Closing.lean`),
* `hK5 : HypK5`, `hSt6 : HypSt6L26`, `hSt7 : HypSt7R`, `hR17 hR29 hR65 : HypStR*`,
* `hAcc : HypAcc`, `hP1 : HypP1`, `hP2 : HypP2`, `hBand : HypBand`.

Structure (the ZoneLow / ZoneFar tilings, `K6/Bridge/Zone.lean` `caseKs6_of_zones`):
* ZoneFar (`11/2 ≤ w0 < 8`, `59/5 w0 < w1`): `w0 ≥ 31/4` Lemma U; else `w1 ≥ 60 w0` SlabU; else `PUp` (Theorem U').
* ZoneLow (`w0 < 11/2`, six speeds `≥ 8`, hence `w1 ≥ 8`): outside the 12 leftover pieces `HypAcc`; inside them `P1`, `P2`, or `w1 ≥ 16` (`P3`:
  `w1 ≥ 320` by `uLow_proof` from `St 6 L26`, else `HypBand`).
-/

open CoveringAtInfinity Delta5.Plan.All Delta5.K6.Bridge

namespace Delta5.WrittenT
open Delta5.Written

/-- the point `(w0, w1, w2)` of a sorted tuple lies in the closed box (the ledger boxes are half-open, so closed membership is weaker). -/
def BoxMem (b : Box3) (w : Fin 7 → ℝ) : Prop :=
  (b.a1 : ℝ) ≤ w 0 ∧ w 0 ≤ (b.b1 : ℝ) ∧ (b.a2 : ℝ) ≤ w 1 ∧ w 1 ≤ (b.b2 : ℝ) ∧ b.base.ok (w 2)

/-- a certified box covers every sorted `w ≥ 1` in it. -/
theorem box_cov {b : Box3} (hb : b.node) {w : Fin 7 → ℝ} (hm : Monotone w) (hw : ∀ i, 1 ≤ w i)
    (h : BoxMem b w) : Covered 2 (delta 7) w := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have e : ext w 2 = w 2 := by
    first
    | exact ext_of_lt w (by norm_num)
    | simpa using ext_of_lt w (show 2 < 7 by norm_num)
  refine nodeSem_covered hb hm hw ?_ ?_
  · simp only [Delta5.K6.InB, ext_zero, zero_add, ext_one, and_true]
    exact ⟨⟨h1, h2⟩, h3, h4⟩
  · show b.base.ok (ext w 2)
    rw [e]; exact h5

/-- closed membership with `Box3.okz` implies `BoxMem` (`Base.ok` form) -/
theorem boxT_to_box {b : Box3} {w : Fin 7 → ℝ} (h : BoxMemT b w) : BoxMem b w := by
  obtain ⟨a, b', c, d, e⟩ := h
  refine ⟨a, b', c, d, ?_⟩
  have := (okz_eq b (w 2)).1 e
  unfold Box3.base
  revert this
  cases b.b3 <;> intro this <;> exact this

/-- S1, now proved by `Tiling.Final`. -/
theorem p1_tiling (w : Fin 7 → ℝ) (h0 : 1 ≤ w 0) (h1 : w 0 < 5) (h2 : 8 ≤ w 1) (h3 : w 1 < 16)
    (h4 : w 1 ≤ w 2) (h5 : w 2 < 32) : ∃ b ∈ p1Boxes, BoxMem b w := by
  obtain ⟨b, hb, hm⟩ := p1_tiling_T w h0 h1 h2 h3 h4 h5
  exact ⟨b, hb, boxT_to_box hm⟩

/-- S2, now proved by `Tiling.Final`. -/
theorem p2_tiling (w : Fin 7 → ℝ) (h0 : 1 ≤ w 0) (h1 : w 0 < 11 / 2) (h2 : 14 ≤ w 1) (h3 : w 1 < 16)
    (h4 : w 1 ≤ w 2) : ∃ b ∈ p2Boxes, BoxMem b w := by
  obtain ⟨b, hb, hm⟩ := p2_tiling_T w h0 h1 h2 h3 h4
  exact ⟨b, hb, boxT_to_box hm⟩

/-- the leftover pieces are in `P1 ∪ P2 ∪ {w1 ≥ 16}` -/
theorem leftover_cases {w : Fin 7 → ℝ} (hL : leftover w) :
    (w 0 < 5 ∧ w 2 < 32) ∨ 14 ≤ w 1 ∨ 16 ≤ w 1 := by
  unfold leftover at hL
  rcases hL with
    ⟨a1, a2, a3, a4, a5, a6⟩ | ⟨b1, b2, b3, b4, b5, b6⟩ | ⟨c1, c2, c3, c4, c5, c6⟩ |
    ⟨d1, d2, d3, d4, d5, d6⟩ | ⟨e1, e2, e3, e4, e5, e6⟩ | ⟨f1, f2, f3, f4, f5, f6⟩ |
    ⟨g1, g2, g3, g4, g5, g6⟩ | ⟨h1, h2, h3, h4, h5⟩ | ⟨i1, i2, i3, i4, i5⟩ |
    ⟨j1, j2, j3, j4, j5⟩ | ⟨k1, k2, k3, k4, k5⟩ | ⟨l1, l2, l3, l4⟩ <;>
  first
  | exact Or.inl ⟨by linarith, by linarith⟩
  | exact Or.inr (Or.inl (by linarith))
  | exact Or.inr (Or.inr (by linarith))

theorem zoneLow_proof (hSt6 : HypSt6L26) (hAcc : HypAcc) (hP1 : HypP1) (hP2 : HypP2) (hBand : HypBand) :
    ZoneLow := by
  intro w hm hw ⟨h0, hk⟩
  have h8 : 8 ≤ w 1 := eight_le_of_card_big w hm hk
  have h12 : w 1 ≤ w 2 := hm (by decide)
  have h01 : w 0 ≤ w 1 := hm (by decide)
  by_cases hL : leftover w
  · by_cases h16 : 16 ≤ w 1
    · by_cases h320 : w 1 < 320
      · exact hBand w hm hw ⟨h0, h16, h320⟩
      · exact (uLow_proof hSt6) w hm hw ⟨h0, not_lt.1 h320⟩
    · push_neg at h16
      rcases leftover_cases hL with ⟨a, b⟩ | h14 | h
      · obtain ⟨b', hb', hmem⟩ := p1_tiling w (hw 0) a h8 h16 h12 b
        exact box_cov (hP1 b' hb') hm hw hmem
      · obtain ⟨b', hb', hmem⟩ := p2_tiling w (hw 0) h0 h14 h16 h12
        exact box_cov (hP2 b' hb') hm hw hmem
      · exact absurd h (not_le.2 h16)
  · exact hAcc w hm hw ⟨h0, h8, hL⟩

theorem zoneFar_proof (hSt6 : HypSt6L26) (hR17 : HypStR17) (hR29 : HypStR29) (hR65 : HypStR65) :
    ZoneFar := by
  intro w hm hw ⟨ha, hb, hc⟩
  by_cases h1 : 31 / 4 ≤ w 0
  · exact (lemmaU_proof hSt6) w hm hw ⟨h1, hc.le⟩
  · push_neg at h1
    by_cases h2 : 60 * w 0 ≤ w 1
    · exact (slabU_proof hSt6) w hm hw ⟨ha, h1.le, h2⟩
    · push_neg at h2
      exact (pu_proof hR17 hR29 hR65) w hm hw ⟨ha, h1.le, hc.le, h2.le⟩

/-- CaseKs 6 from the zone hypotheses. -/
theorem caseKs6_all (hSt6 : HypSt6L26) (hSt7 : HypSt7R) (hR17 : HypStR17) (hR29 : HypStR29)
    (hR65 : HypStR65) (hAcc : HypAcc) (hP1 : HypP1) (hP2 : HypP2) (hBand : HypBand) : CaseKs 6 :=
  caseKs6_of_zones hSt7 (zoneLow_proof hSt6 hAcc hP1 hP2 hBand) (zoneFar_proof hSt6 hR17 hR29 hR65)

/-- CaseKs 7 from Lemma U, the S7 coverage lemma, `St 6 L26` and `St7R S7`. -/
theorem caseKs7_all (hSt6 : HypSt6L26) (hSt7 : HypSt7R) : CaseKs 7 :=
  Delta5.K7.caseKs7_of_tiles lemmaU_proof Delta5.K7.s7Coverage hSt6 hSt7

/-- CaseKs 5 from the slab statements (`K5Target` is `CaseKs 5` by `Iff.rfl`). -/
theorem caseKs5_all (hK5 : HypK5) : CaseKs 5 := Delta5.Plan.K5.K5_of_slabs hK5

/-- **`N_7 = 2`, conditional on the listed hypotheses** (and on the two ledger sorries S1, S2). -/
theorem N7_of_all (h4 : CaseLe4) (hK5 : HypK5) (hSt6 : HypSt6L26) (hSt7 : HypSt7R)
    (hR17 : HypStR17) (hR29 : HypStR29) (hR65 : HypStR65)
    (hAcc : HypAcc) (hP1 : HypP1) (hP2 : HypP2) (hBand : HypBand) : riffordN 7 = 2 :=
  riffordN_seven_eq_two h4 (caseKs5_all hK5)
    (caseKs6_all hSt6 hSt7 hR17 hR29 hR65 hAcc hP1 hP2 hBand) (caseKs7_all hSt6 hSt7)

end Delta5.WrittenT

#print axioms Delta5.WrittenT.N7_of_all
