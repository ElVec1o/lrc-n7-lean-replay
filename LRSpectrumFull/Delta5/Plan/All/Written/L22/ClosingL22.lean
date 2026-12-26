import LRSpectrumFull.Delta5.Plan.All.Written.L22.Bridge
import LRSpectrumFull.Delta5.N7K4S.FinalS

/-!
# Written.L22.ClosingL22: K <= 4 discharged by `K4_final`, ZoneFar from the single hypothesis `St 6 L22`

Analogue of `ClosingT`, with `HypStR17/29/65` replaced by `HypStL22`.
-/

open CoveringAtInfinity Delta5.Plan.All Delta5.K6.Bridge

namespace Delta5.WrittenT
open Delta5.Written

theorem N7_of_hyps_L22 (hK5 : HypK5) (hSt6 : HypSt6L26) (hSt7 : HypSt7R)
    (hL22 : HypStL22)
    (hAcc : HypAcc) (hP1 : HypP1) (hP2 : HypP2) (hBand : HypBand) : riffordN 7 = 2 :=
  N7_of_all_L22 Delta5.N7K4.K4_final hK5 hSt6 hSt7 hL22 hAcc hP1 hP2 hBand

end Delta5.WrittenT

#print axioms Delta5.Written.L22_ok
#print axioms Delta5.Written.align_sound
#print axioms Delta5.Written.zoneL22
#print axioms Delta5.WrittenT.zoneFar_proof_L22
#print axioms Delta5.WrittenT.caseKs6_all_L22
#print axioms Delta5.WrittenT.N7_of_all_L22
#print axioms Delta5.WrittenT.N7_of_hyps_L22
