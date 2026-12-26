import LRSpectrumFull.Delta5.K5.StFast.Load

open RiffordN6D9.Ck Delta5.K5.StFast.Load

def S_L1a : Stmt := stList 4 [(1, (0 : Int)), (2, (0 : Int))]
stf_cells C_L1a "data/st5base/sfb/L1a_cells.sfb"
