import LRSpectrumFull.Delta5.WorstTime.D3RA
import LRSpectrumFull.Delta5.WorstTime.D3RB
import LRSpectrumFull.Delta5.WorstTime.Ph3

/-! Tampered-witness negative controls: one entry of a genuine certificate is changed, the kernel
evaluation of the checker returns `false`.  (Each line is a theorem; a line that did not reject would not
compile and was removed.) -/

set_option maxRecDepth 200000

namespace Delta5.WorstTime.Controls2
open Zone

-- zone certificate `d3_RA`: the genuine one is accepted (as in `D3RA.cert_ok`) ...
theorem zone_genuine : check D3RA.pr 1000 D3RA.cert = true := D3RA.cert_ok
-- ... and one changed lap-cell key entry (m_3: 8 -> 7), one changed facet (0,2 -> 1,2), one changed m_2 (2 -> 3) is not
theorem zone_tamper_key3 : check D3RA.pr 1000 (D3RA.cert.set 4 7) = false := by decide +kernel
theorem zone_tamper_facet : check D3RA.pr 1000 (D3RA.cert.set 6 1) = false := by decide +kernel
theorem zone_tamper_key2 : check D3RA.pr 1000 (D3RA.cert.set 3 3) = false := by decide +kernel
-- zone certificate `d3_RB`
theorem zoneB_tamper_key : check D3RB.pr 1000 (D3RB.cert.set 3 4) = false := by decide +kernel

-- phase certificate PHI(5,2,3): the genuine one is accepted; one witness (j, vp, vq of the first leaf) changed is not
theorem phase_genuine : Phase.check Ph3.cfg 1000 Ph3.lo Ph3.hi Ph3.cert = true := Ph3.cert_ok
theorem phase_tamper_j : Phase.check Ph3.cfg 1000 Ph3.lo Ph3.hi (Ph3.cert.set 19 2) = false := by decide +kernel
theorem phase_tamper_vp : Phase.check Ph3.cfg 1000 Ph3.lo Ph3.hi (Ph3.cert.set 20 2) = false := by decide +kernel
theorem phase_tamper_vq : Phase.check Ph3.cfg 1000 Ph3.lo Ph3.hi (Ph3.cert.set 21 9) = false := by decide +kernel
theorem phase_tamper_mid : Phase.check Ph3.cfg 1000 Ph3.lo Ph3.hi (Ph3.cert.set 2 1) = false := by decide +kernel

end Delta5.WorstTime.Controls2
