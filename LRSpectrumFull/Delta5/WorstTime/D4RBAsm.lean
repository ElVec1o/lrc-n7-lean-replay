import LRSpectrumFull.Delta5.WorstTime.D4RBPr
import LRSpectrumFull.Delta5.WorstTime.LoadR
import LRSpectrumFull.Delta5.WorstTime.D4RBP0
import LRSpectrumFull.Delta5.WorstTime.D4RBP1
import LRSpectrumFull.Delta5.WorstTime.D4RBP2
import LRSpectrumFull.Delta5.WorstTime.D4RBP3
import LRSpectrumFull.Delta5.WorstTime.D4RBP4
import LRSpectrumFull.Delta5.WorstTime.D4RBP5
import LRSpectrumFull.Delta5.WorstTime.D4RBP6
import LRSpectrumFull.Delta5.WorstTime.D4RBP7
import LRSpectrumFull.Delta5.WorstTime.D4RBP8
import LRSpectrumFull.Delta5.WorstTime.D4RBP9
import LRSpectrumFull.Delta5.WorstTime.D4RBQ1

/-! Assembly of the `d4_RB` hierarchy: `Delta5.WorstTime.D4RB.G.top : TopCov pr 1000 L`. -/
set_option Elab.async false
zone_rootR Delta5.WorstTime.D4RB.G Delta5.WorstTime.D4RB.pr "data/zone/d4rb_top.txt" "data/zone/d4rb_ord.txt" "data/zone/d4rb_pcs.txt"
#check @Delta5.WorstTime.D4RB.G.top
