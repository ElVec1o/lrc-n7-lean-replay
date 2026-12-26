import LRSpectrumFull.Delta5.K5.StFast.Load

open RiffordN6D9.Ck Delta5.K5.StFast.Load

def S_L1c : Stmt := stList 4 [(2, (0 : Int)), (3, (0 : Int))]
stf_cells C_L1c "data/st5base/sfb/L1c_cells.sfb"
