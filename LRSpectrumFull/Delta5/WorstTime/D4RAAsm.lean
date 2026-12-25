import LRSpectrumFull.Delta5.WorstTime.D4RAPr
import LRSpectrumFull.Delta5.WorstTime.LoadQ
import LRSpectrumFull.Delta5.WorstTime.D4RAP0
import LRSpectrumFull.Delta5.WorstTime.D4RAH0

/-! Assembly of the `d4_RA` chunks (queue holes): `Delta5.WorstTime.D4RA.G.top : TopHolesOKQ pr 1000`. -/
set_option Elab.async false
zone_topQ Delta5.WorstTime.D4RA.G Delta5.WorstTime.D4RA.pr "data/zone/d4ra_top.txt"
#check @Delta5.WorstTime.D4RA.G.top
