import LRSpectrumFull.Delta5.K5.StFast.Load

open RiffordN6D9.Ck Delta5.K5.StFast.Load

def S_Small : Stmt := stList 5 [(1, (0 : Int)), (4, (1 : Int)), (5, (0 : Int))]
stf_cells C_Small "data/st5base/sfb/Small_cells.sfb"
