import Lean
import LRSpectrumFull.Delta5.N7K4S.CSem
import LRSpectrumFull.Delta5.N7K4.Load

/-!
# N7K4S.Sem4: the semantic half of the loader for the counted-leaf checker

`n7_chunk_sem4 Base "file" D` reads a slim chunk file (per piece: header row, empty row, holes row, empty row) and adds, for
each piece `id`, `Base.p<id>.sem : Sem D Base.p<id>.mat`, from `CCore.chkCP_sem`, the imported theorem
`Base.p<id>.chk : CCore.chkCP D mat H code n = true` and the children's `.sem`. No kernel computation happens here.
It is `N7K4S.Sem3` with `Fast.chkP_sem` replaced by `CCore.chkCP_sem`.
-/

open Lean Elab Command
open Delta5.N7K4.Load

namespace Delta5.N7K4S.Sem4

def addPieceSem (base : Name) (D : Nat) (hdr : Array Nat) (holesRow : String) : CoreM Unit := do
  let id := hdr[0]!
  let nm := pieceName base id
  let holes := nums holesRow
  let semT (m : Expr) : Expr := mkApp2 (mkConst `Delta5.N7K4.Sem) (natE D) m
  let allT (l : Expr) : Expr := mkApp2 (mkConst `Delta5.N7K4.AllSem) (natE D) l
  let mut pf := mkConst ``True.intro
  let mut lst := mkApp (mkConst ``List.nil [0]) matT
  for h in holes.reverse do
    let hm := mkConst ((pieceName base h).str "mat")
    pf := mkAppN (mkConst ``And.intro) #[semT hm, allT lst, mkConst ((pieceName base h).str "sem"), pf]
    lst := mkApp3 (mkConst ``List.cons [0]) matT hm lst
  let hD3 : Expr := mkConst `Delta5.N7K4.three_le_nine
  let sem := mkAppN (mkConst `Delta5.N7K4S.CCore.chkCP_sem) #[natE D, hD3, mkConst (nm.str "mat"), mkConst (nm.str "H"),
    mkConst (nm.str "code"), natE hdr[1]!, mkConst (nm.str "chk"), pf]
  addThm (nm.str "sem") (semT (mkConst (nm.str "mat"))) sem

syntax (name := n7ChunkSem4) "n7_chunk_sem4 " ident str num : command

@[command_elab n7ChunkSem4] def elabChunkSem4 : CommandElab := fun stx => do
  let base := stx[1].getId
  let txt ← IO.FS.readFile stx[2].isStrLit?.get!
  let D := stx[3].isNatLit?.get!
  let ls := (txt.splitOn "\n").toArray
  let np := ls.size / 4
  for p in [0:np] do
    let hdr := nums ls[4 * p]!
    liftCoreM <| addPieceSem base D hdr ls[4 * p + 2]!
  logInfo m!"n7_chunk_sem4 {base}: {np} semantic theorems added"

end Delta5.N7K4S.Sem4
