import Lean
import LRSpectrumFull.Delta5.N7K4.Core

/-!
# N7K4.Load: loader for piece files (untrusted metaprogramming)

`n7_pieces Base "file" D a b` reads the groups `p ∈ [a,b)` (four lines each: `id ntokens nholes`; the 64 matrix entries as
`p q` pairs; the hole ids; the stream) and adds, for each piece `id`,
`Base.p<id>.mat`, `Base.p<id>.H` (the list of the hole pieces' matrices), `Base.p<id>.s` (the stream, chunked),
and the theorem `Base.p<id>.chk : chk D mat H s = true := Eq.refl true`, checked by the kernel (no `native_decide`).
The kernel type-checks every added declaration, so nothing here is trusted.
-/

open Lean Elab Command

namespace Delta5.N7K4.Load

def natE (n : Nat) : Expr := mkRawNatLit n
def natT : Expr := mkConst ``Nat
def entT : Expr := mkApp2 (mkConst ``Prod [0, 0]) natT natT
def matT : Expr := natT
def matListT : Expr := mkApp (mkConst ``List [0]) matT
def natListT : Expr := mkApp (mkConst ``List [0]) natT

def entE (p q : Nat) : Expr := mkApp4 (mkConst ``Prod.mk [0, 0]) natT natT (natE p) (natE q)

/-- the packed matrix: `Σ_k (p_k 2^128 + q_k) 2^(256 k)` as a literal -/
def matE (flat : Array Nat) : Expr := Id.run do
  let k := flat.size / 2
  let mut v : Nat := 0
  for jj in [0:k] do
    let j := k - 1 - jj
    v := v * 2^256 + (flat[2 * j]! * 2^128 + flat[2 * j + 1]!)
  return natE v

def listE (xs : Array Nat) (tail : Expr) : Expr :=
  xs.foldr (fun x t => mkApp3 (mkConst ``List.cons [0]) natT (natE x) t) tail

def addDef (n : Name) (ty v : Expr) : CoreM Unit :=
  addDecl <| Declaration.defnDecl
    { name := n, levelParams := [], type := ty, value := v, hints := .abbrev, safety := .safe }

def addThm (n : Name) (ty v : Expr) : CoreM Unit :=
  addDecl <| Declaration.thmDecl { name := n, levelParams := [], type := ty, value := v }

def addList (n : Name) (xs : Array Nat) (chunk : Nat := 4096) : CoreM Unit := do
  let nch := max 1 ((xs.size + chunk - 1) / chunk)
  let mut tail := mkApp (mkConst ``List.nil [0]) natT
  for c in (List.range nch).reverse do
    let part := xs.extract (c * chunk) ((c + 1) * chunk)
    let nm := if c == 0 then n else n.str s!"c{c}"
    addDef nm natListT (listE part tail)
    tail := mkConst nm

def nums (s : String) : Array Nat :=
  (s.splitOn " ").foldl (fun acc w => match w.trim.toNat? with | some v => acc.push v | none => acc) #[]

def eqTrue (e : Expr) : Expr := mkApp3 (mkConst ``Eq [1]) (mkConst ``Bool) e (mkConst ``Bool.true)
def reflTrue : Expr := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)

def chkE (D : Nat) (M H s : Expr) : Expr := mkAppN (mkConst ``Delta5.N7K4.chk) #[natE D, M, H, s]

def pieceName (base : Name) (id : Nat) : Name := base.str s!"p{id}"

/-- add one piece: constants `.mat`, `.H`, `.s` and the checked theorem `.chk`. Returns the kernel time in ms. -/
def addPiece (base : Name) (D : Nat) (hdr : Array Nat) (matRow holesRow strRow : String) (doChk : Bool := true) : CoreM Nat := do
  let id := hdr[0]!
  let nm := pieceName base id
  let mat := nums matRow
  let holes := nums holesRow
  let s := nums strRow
  addDef (nm.str "mat") matT (matE mat)
  let hl := holes.foldr (fun h t => mkApp3 (mkConst ``List.cons [0]) matT (mkConst ((pieceName base h).str "mat")) t)
    (mkApp (mkConst ``List.nil [0]) matT)
  addDef (nm.str "H") matListT hl
  addList (nm.str "s") s
  if !doChk then return 0
  let t0 ← IO.monoMsNow
  addThm (nm.str "chk") (eqTrue (chkE D (mkConst (nm.str "mat")) (mkConst (nm.str "H")) (mkConst (nm.str "s")))) reflTrue
  let t1 ← IO.monoMsNow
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
  let sem := mkAppN (mkConst `Delta5.N7K4.chk_sem) #[natE D, hD3, mkConst (nm.str "mat"), mkConst (nm.str "H"), mkConst (nm.str "s"),
    mkConst (nm.str "chk"), pf]
  addThm (nm.str "sem") (semT (mkConst (nm.str "mat"))) sem
  return t1 - t0

syntax (name := n7Pieces) "n7_pieces " ident str num num num : command

@[command_elab n7Pieces] def elabPieces : CommandElab := fun stx => do
  let base := stx[1].getId
  let txt ← IO.FS.readFile stx[2].isStrLit?.get!
  let D := stx[3].isNatLit?.get!
  let a := stx[4].isNatLit?.get!
  let b := stx[5].isNatLit?.get!
  let ls := (txt.splitOn "\n").toArray
  let mut tot := 0
  for p in [a:b] do
    let hdr := nums ls[4 * p]!
    let t ← liftCoreM <| addPiece base D hdr ls[4 * p + 1]! ls[4 * p + 2]! ls[4 * p + 3]!
    logInfo m!"piece {hdr[0]!}: {hdr[1]!} tokens, {hdr[2]!} holes, kernel {t} ms"
    tot := tot + t
  logInfo m!"n7_pieces {base}: pieces {a}..{b}, kernel total {tot} ms"

syntax (name := n7Data) "n7_data " ident str num num : command

@[command_elab n7Data] def elabData : CommandElab := fun stx => do
  let base := stx[1].getId
  let txt ← IO.FS.readFile stx[2].isStrLit?.get!
  let a := stx[3].isNatLit?.get!
  let b := stx[4].isNatLit?.get!
  let ls := (txt.splitOn "\n").toArray
  for p in [a:b] do
    let hdr := nums ls[4 * p]!
    let _ ← liftCoreM <| addPiece base 9 hdr ls[4 * p + 1]! ls[4 * p + 2]! ls[4 * p + 3]! false

end Delta5.N7K4.Load
