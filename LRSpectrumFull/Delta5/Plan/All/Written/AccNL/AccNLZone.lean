import LRSpectrumFull.Delta5.Plan.All.Written.L22.ClosingL22

/-!
# Written.AccNL.AccNLZone: `HypAccNL` (hAcc without `leftover`) and the re-split of `zoneLow`
(HACC_NOLEFTOVER, Sonnet 5.5, 2026-12-31.  WRITTEN, NOT COMPILED.  NO `sorry` in this file.)

Intended dev-tree path: `LRSpectrumFull/Delta5/Plan/All/Written/AccNL/AccNLZone.lean`.  It only ADDS names; no existing file is edited.

Old split (`zoneLow_proof`, AssemblyT): `leftover w` -> {w1 >= 16: band/uLow; P1; P2}, `¬ leftover w` -> hAcc.
New split (every `w` with `w 0 < 11/2`, `8 <= w 1`):
  16 <= w1                          -> HypBand (w1 < 320) or `uLow_proof hSt6` (w1 >= 320)     [as before]
  14 <= w1 < 16                     -> HypP2 via `p2_tiling`  (hyps: 1 <= w0 < 11/2, 14 <= w1 < 16, w1 <= w2)
  w1 < 14, w0 < 5, w2 < 32          -> HypP1 via `p1_tiling`  (hyps: 1 <= w0 < 5, 8 <= w1 < 16, w1 <= w2 < 32)
  w1 < 14, not (w0 < 5 and w2 < 32) -> HypAccNL   i.e. 5 <= w0 or 32 <= w2
-/

open CoveringAtInfinity Delta5.Plan.All Delta5.K6.Bridge

namespace Delta5.WrittenT
open Delta5.Written

/-- hAcc without `leftover`: the part of ZoneLow with `8 <= w1 < 14` and (`5 <= w0` or `32 <= w2`).
In cells: A1 (z1 in [5,11/2), z3 <= 32, k = 8..13) and A2 (z3 >= 32, k = 8..13). -/
def HypAccNL : Prop :=
  Delta5.K7.CovOn (fun w => w 0 < 11 / 2 ∧ 8 ≤ w 1 ∧ w 1 < 14 ∧ (5 ≤ w 0 ∨ 32 ≤ w 2))

/-- the new hypothesis is weaker than the old one (its region misses all 12 leftover pieces) -/
theorem hAccNL_of_old (h : HypAcc) : HypAccNL := by
  intro w hm hw ⟨h0, h8, h14, hc⟩
  refine h w hm hw ⟨h0, h8, ?_⟩
  intro hL
  rcases leftover_cases hL with ⟨a, b⟩ | h14' | h16
  · rcases hc with hc | hc <;> linarith
  · linarith
  · linarith

theorem zoneLow_proof_NL (hSt6 : HypSt6L26) (hAcc : HypAccNL) (hP1 : HypP1) (hP2 : HypP2)
    (hBand : HypBand) : ZoneLow := by
  intro w hm hw ⟨h0, hk⟩
  have h8 : 8 ≤ w 1 := eight_le_of_card_big w hm hk
  have h12 : w 1 ≤ w 2 := hm (by decide)
  by_cases h16 : 16 ≤ w 1
  · by_cases h320 : w 1 < 320
    · exact hBand w hm hw ⟨h0, h16, h320⟩
    · exact (uLow_proof hSt6) w hm hw ⟨h0, not_lt.1 h320⟩
  · push_neg at h16
    by_cases h14 : 14 ≤ w 1
    · obtain ⟨b', hb', hmem⟩ := p2_tiling w (hw 0) h0 h14 h16 h12
      exact box_cov (hP2 b' hb') hm hw hmem
    · push_neg at h14
      by_cases hl : w 0 < 5 ∧ w 2 < 32
      · obtain ⟨b', hb', hmem⟩ := p1_tiling w (hw 0) hl.1 h8 h16 h12 hl.2
        exact box_cov (hP1 b' hb') hm hw hmem
      · refine hAcc w hm hw ⟨h0, h8, h14, ?_⟩
        by_contra hc
        push_neg at hc
        exact hl ⟨hc.1, hc.2⟩

/-- `CaseKs 6` (ZoneFar from `St 6 L22`, ZoneLow with the new split) -/
theorem caseKs6_all_L22_NL (hSt6 : HypSt6L26) (hSt7 : HypSt7R) (hL22 : HypStL22)
    (hAcc : HypAccNL) (hP1 : HypP1) (hP2 : HypP2) (hBand : HypBand) : CaseKs 6 :=
  caseKs6_of_zones hSt7 (zoneLow_proof_NL hSt6 hAcc hP1 hP2 hBand) (zoneFar_proof_L22 hL22)

theorem N7_of_all_L22_NL (h4 : CaseLe4) (hK5 : HypK5) (hSt6 : HypSt6L26) (hSt7 : HypSt7R)
    (hL22 : HypStL22) (hAcc : HypAccNL) (hP1 : HypP1) (hP2 : HypP2) (hBand : HypBand) :
    riffordN 7 = 2 :=
  riffordN_seven_eq_two h4 (caseKs5_all hK5)
    (caseKs6_all_L22_NL hSt6 hSt7 hL22 hAcc hP1 hP2 hBand) (caseKs7_all hSt6 hSt7)

/-- replaces `N7_of_hyps_L22`: the only change is `HypAcc` -> `HypAccNL` -/
theorem N7_of_hyps_L22_NL (hK5 : HypK5) (hSt6 : HypSt6L26) (hSt7 : HypSt7R)
    (hL22 : HypStL22)
    (hAcc : HypAccNL) (hP1 : HypP1) (hP2 : HypP2) (hBand : HypBand) : riffordN 7 = 2 :=
  N7_of_all_L22_NL Delta5.N7K4.K4_final hK5 hSt6 hSt7 hL22 hAcc hP1 hP2 hBand

end Delta5.WrittenT

#print axioms Delta5.WrittenT.zoneLow_proof_NL
#print axioms Delta5.WrittenT.N7_of_hyps_L22_NL
