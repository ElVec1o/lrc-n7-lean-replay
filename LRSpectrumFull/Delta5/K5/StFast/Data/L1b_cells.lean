import LRSpectrumFull.Delta5.K5.StFast.Load

open RiffordN6D9.Ck Delta5.K5.StFast.Load

def S_L1b : Stmt := stList 4 [(1, (0 : Int)), (3, (0 : Int))]
stf_cells C_L1b "data/st5base/sfb/L1b_cells.sfb"
