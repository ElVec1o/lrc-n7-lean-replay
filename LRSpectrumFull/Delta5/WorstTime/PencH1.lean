import LRSpectrumFull.Delta5.WorstTime.PencPr
import LRSpectrumFull.Delta5.WorstTime.LoadQ
import LRSpectrumFull.Delta5.WorstTime.PencP0
import LRSpectrumFull.Delta5.WorstTime.PencP1
import LRSpectrumFull.Delta5.WorstTime.PencP2
import LRSpectrumFull.Delta5.WorstTime.PencH0

set_option Elab.async false
zone_holesQ Delta5.WorstTime.Penc.G Delta5.WorstTime.Penc.pr "data/zone/penc_top.txt" "data/zone/penc_ord.txt" 0 75
