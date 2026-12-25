import LRSpectrumFull.Delta5.WorstTime.D2R417
import LRSpectrumFull.Delta5.WorstTime.Ph3

namespace Delta5.WorstTime.Controls

/-- Negative control: the zone checker rejects an empty or truncated certificate. -/
theorem zone_empty_rejected : Zone.check D2R417.pr 1000 [] = false := by decide +kernel
theorem zone_truncated_rejected :
    Zone.check D2R417.pr 1000 (D2R417.cert.take 20) = false := by decide +kernel
/-- Negative control: skipping the root of the phase certificate is rejected. -/
theorem phase_skip_rejected : Phase.check Ph3.cfg 1000 Ph3.lo Ph3.hi [0] = false := by decide +kernel
theorem phase_truncated_rejected :
    Phase.check Ph3.cfg 1000 Ph3.lo Ph3.hi (Ph3.cert.take 50) = false := by decide +kernel

end Delta5.WorstTime.Controls
