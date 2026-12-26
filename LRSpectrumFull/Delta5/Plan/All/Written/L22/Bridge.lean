import LRSpectrumFull.Delta5.Plan.All.Written.L22.Cover
import LRSpectrumFull.Delta5.Plan.All.Written.AssemblyT

/-!
# Written.L22.Bridge: `ZoneFar` from the single hypothesis `St 6 L22`, and the `N_7` chain (WRITTEN, NOT COMPILED)

(LEAN_L22, Sonnet 5.5, 2026-12-26.  No unproved step of its own; the other hypotheses are exactly those of `Written.AssemblyT`.)

ZoneFar = `11/2 ≤ w0 < 8 ∧ 59/5 w0 < w1`.  Here `w0 < 8 ≤ 10`, and `59/5 w0 < w1` gives `128/11 w0 ≤ w1` because `128/11 < 59/5`
(`640 < 649`) and `w0 ≥ 0`.  So the `r ∈ (0, 5/59)` range of ZoneFar sits inside `(0, 11/128]` (`5/59 < 11/128` iff `640 < 649`).
The case `w0 > 10` never occurs in ZoneFar (w0 < 8).
-/

open CoveringAtInfinity Delta5.Plan.All Delta5.K6.Bridge

namespace Delta5.WrittenT
open Delta5.Written

/-- `St(6; L22)` as a named hypothesis -/
def HypStL22 : Prop := Delta5.K7.St 6 L22

/-- numeric facts used in the bridge -/
theorem l22_numerics : (5 / 59 : ℚ) < 11 / 128 ∧ (128 / 11 : ℚ) < 59 / 5 := by norm_num

/-- `ZoneFar` from `St 6 L22` alone: replaces `lemmaU_proof`, `slabU_proof`, `pu_proof` (and `HypStR17/29/65`) in `zoneFar_proof`. -/
theorem zoneFar_proof_L22 (h : HypStL22) : ZoneFar := by
  intro w hm hw ⟨ha, hb, hc⟩
  exact zoneL22 h w hm hw ⟨ha, by linarith, by linarith⟩

/-- `CaseKs 6` with ZoneFar from `L22` (ZoneLow as in AssemblyT: still needs `St 6 L26` for `uLow_proof`). -/
theorem caseKs6_all_L22 (hSt6 : HypSt6L26) (hSt7 : HypSt7R) (hL22 : HypStL22)
    (hAcc : HypAcc) (hP1 : HypP1) (hP2 : HypP2) (hBand : HypBand) : CaseKs 6 :=
  caseKs6_of_zones hSt7 (zoneLow_proof hSt6 hAcc hP1 hP2 hBand) (zoneFar_proof_L22 hL22)

/-- `N_7 = 2` with `HypStR17/29/65` replaced by the single `HypStL22` (all else as `N7_of_all`). -/
theorem N7_of_all_L22 (h4 : CaseLe4) (hK5 : HypK5) (hSt6 : HypSt6L26) (hSt7 : HypSt7R)
    (hL22 : HypStL22) (hAcc : HypAcc) (hP1 : HypP1) (hP2 : HypP2) (hBand : HypBand) : riffordN 7 = 2 :=
  riffordN_seven_eq_two h4 (caseKs5_all hK5)
    (caseKs6_all_L22 hSt6 hSt7 hL22 hAcc hP1 hP2 hBand) (caseKs7_all hSt6 hSt7)

end Delta5.WrittenT

#print axioms Delta5.WrittenT.N7_of_all_L22
