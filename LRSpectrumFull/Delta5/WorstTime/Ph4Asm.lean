import LRSpectrumFull.Delta5.WorstTime.Ph4Cfg
import LRSpectrumFull.Delta5.WorstTime.LoadPR
import LRSpectrumFull.Delta5.WorstTime.Ph4P0
import LRSpectrumFull.Delta5.WorstTime.Ph4P1
import LRSpectrumFull.Delta5.WorstTime.Ph4P2
import LRSpectrumFull.Delta5.WorstTime.Ph4P3
import LRSpectrumFull.Delta5.WorstTime.Ph4P4
import LRSpectrumFull.Delta5.WorstTime.Ph4P5
import LRSpectrumFull.Delta5.WorstTime.Ph4P6
import LRSpectrumFull.Delta5.WorstTime.Ph4P7
import LRSpectrumFull.Delta5.WorstTime.Ph4P8
import LRSpectrumFull.Delta5.WorstTime.Ph4P9
import LRSpectrumFull.Delta5.WorstTime.Ph4P10
import LRSpectrumFull.Delta5.WorstTime.Ph4P11
import LRSpectrumFull.Delta5.WorstTime.Ph4P12
import LRSpectrumFull.Delta5.WorstTime.Ph4P13
import LRSpectrumFull.Delta5.WorstTime.Ph4Q1

/-! Assembly of the PHI(6,3,4) hierarchy: `Delta5.WorstTime.Ph4.G.top : TopCovP cfg 1000 5 lo hi`. -/
set_option Elab.async false
phase_rootR Delta5.WorstTime.Ph4.G Delta5.WorstTime.Ph4.cfg "data/phase4/ph4_top.txt" "data/phase4/ph4_ord.txt" "data/phase4/ph4_pcs.txt"
#check @Delta5.WorstTime.Ph4.G.top
