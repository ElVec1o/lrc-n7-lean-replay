import LRSpectrumFull.Delta5.WorstTime.PencPr
import LRSpectrumFull.Delta5.WorstTime.LoadQ
import LRSpectrumFull.Delta5.WorstTime.PencP0
import LRSpectrumFull.Delta5.WorstTime.PencP1
import LRSpectrumFull.Delta5.WorstTime.PencP2
import LRSpectrumFull.Delta5.WorstTime.PencH1

/-! Assembly of the `penc` chunks (queue holes): `Delta5.WorstTime.Penc.G.top : TopHolesOKQ pr 1000`. -/
set_option Elab.async false
zone_topQ Delta5.WorstTime.Penc.G Delta5.WorstTime.Penc.pr "data/zone/penc_top.txt"
#check @Delta5.WorstTime.Penc.G.top
