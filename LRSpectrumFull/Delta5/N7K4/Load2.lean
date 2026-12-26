import Lean
import LRSpectrumFull.Delta5.N7K4.Fast
import LRSpectrumFull.Delta5.N7K4.Load

/-!
# N7K4.Load2: chunk loader with packed streams (untrusted metaprogramming)

`n7_chunk Base "file" D` reads all pieces of a chunk file (four lines each, as in `Load`) and adds, for each piece `id`:
`Base.p<id>.mat`, `Base.p<id>.H`, `Base.p<id>.code` (the stream packed into one natural number, 32 bits per token),
the theorem `Base.p<id>.chk : Fast.chkP D mat H code n = true := Eq.refl true` and
`Base.p<id>.sem : Sem D mat` (from `Fast.chkP_sem`, the children's `.sem`).
Every declaration, including each `.chk`, goes through the ordinary `Lean.addDecl`, i.e. is checked by the kernel
when the module is elaborated (no skipped checks, no tasks).
-/

open Lean Elab Command
open Delta5.N7K4.Load

namespace Delta5.N7K4.Load2

def packTokens (s : Array Nat) : Nat := Id.run do
  let mut v : Nat := 0
  for jj in [0:s.size] do
    let j := s.size - 1 - jj
    let t := s[j]!
    if t ≥ 4294967296 then panic! "token too large"
    v := v * 4294967296 + t
  return v

def chkPT (D : Nat) (M H code n : Expr) : Expr :=
  mkAppN (mkConst `Delta5.N7K4.Fast.chkP) #[natE D, M, H, code, n]

/-- add one piece; returns the kernel task for its `.chk` -/
def addPiece2 (base : Name) (D : Nat) (hdr : Array Nat) (matRow holesRow strRow : String) : CoreM Unit := do
  let id := hdr[0]!
  let nm := pieceName base id
  let mat := nums matRow
  let holes := nums holesRow
  let s := nums strRow
  if s.size != hdr[1]! then throwError "piece {id}: token count mismatch"
  addDef (nm.str "mat") matT (matE mat)
  let hl := holes.foldr (fun h t => mkApp3 (mkConst ``List.cons [0]) matT (mkConst ((pieceName base h).str "mat")) t)
    (mkApp (mkConst ``List.nil [0]) matT)
  addDef (nm.str "H") matListT hl
  addDef (nm.str "code") natT (natE (packTokens s))
  let ty := eqTrue (chkPT D (mkConst (nm.str "mat")) (mkConst (nm.str "H")) (mkConst (nm.str "code")) (natE s.size))
  let decl := Declaration.thmDecl { name := nm.str "chk", levelParams := [], type := ty, value := reflTrue }
  Lean.addDecl decl
  -- the semantic theorem, from the children's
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
    mkConst (nm.str "code"), natE s.size, mkConst (nm.str "chk"), pf]
  addThm (nm.str "sem") (semT (mkConst (nm.str "mat"))) sem

syntax (name := n7Chunk) "n7_chunk " ident str num : command

@[command_elab n7Chunk] def elabChunk : CommandElab := fun stx => do
  let base := stx[1].getId
  let txt ← IO.FS.readFile stx[2].isStrLit?.get!
  let D := stx[3].isNatLit?.get!
  let ls := (txt.splitOn "\n").toArray
  let np := ls.size / 4
  let t0 ← IO.monoMsNow
  for p in [0:np] do
    let hdr := nums ls[4 * p]!
    liftCoreM <| addPiece2 base D hdr ls[4 * p + 1]! ls[4 * p + 2]! ls[4 * p + 3]!
  let t1 ← IO.monoMsNow
  logInfo m!"n7_chunk {base}: {np} pieces, all kernel checks passed (ordinary addDecl); {t1 - t0} ms"

end Delta5.N7K4.Load2
