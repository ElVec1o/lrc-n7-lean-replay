import Lean
import LRSpectrumFull.Delta5.N7K4.FastSem
import LRSpectrumFull.Delta5.N7K4.Load

/-!
# N7K4S.Sem3: the semantic half of the chunk loader

`n7_chunk_sem Base "file" D` reads the same chunk file as `n7_chunk_chk` and adds, for each piece `id`,
`Base.p<id>.sem : Sem D Base.p<id>.mat`, from `Fast.chkP_sem`, the already present `Base.p<id>.chk` (imported from the
module made by `N7K4S.Load3`) and the children's `.sem`. No kernel computation happens here: the proof term only names
the `.chk` theorem. It is the second half of `N7K4.Load2.addPiece2`, unchanged.
-/

open Lean Elab Command
open Delta5.N7K4.Load

namespace Delta5.N7K4S.Sem3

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
  let sem := mkAppN (mkConst `Delta5.N7K4.Fast.chkP_sem) #[natE D, hD3, mkConst (nm.str "mat"), mkConst (nm.str "H"),
    mkConst (nm.str "code"), natE hdr[1]!, mkConst (nm.str "chk"), pf]
  addThm (nm.str "sem") (semT (mkConst (nm.str "mat"))) sem

syntax (name := n7ChunkSem) "n7_chunk_sem " ident str num : command

@[command_elab n7ChunkSem] def elabChunkSem : CommandElab := fun stx => do
  let base := stx[1].getId
  let txt ← IO.FS.readFile stx[2].isStrLit?.get!
  let D := stx[3].isNatLit?.get!
  let ls := (txt.splitOn "\n").toArray
  let np := ls.size / 4
  for p in [0:np] do
    let hdr := nums ls[4 * p]!
    liftCoreM <| addPieceSem base D hdr ls[4 * p + 2]!
  logInfo m!"n7_chunk_sem {base}: {np} semantic theorems added"

end Delta5.N7K4S.Sem3
