import LRSpectrumFull.Delta5.K5.StFast.Load

open RiffordN6D9.Ck Delta5.K5.StFast.Load

def S_L1d : Stmt := stList 4 [(1, (0 : Int)), (2, (0 : Int)), (3, (0 : Int))]
stf_cells C_L1d "data/st5base/sfb/L1d_cells.sfb"
