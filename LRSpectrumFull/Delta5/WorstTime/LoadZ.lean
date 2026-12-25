import Lean
import LRSpectrumFull.Delta5.WorstTime.RunH

/-!
# Zone certificate loader (untrusted)

* `zone_parts Base Pr "file"`: the file holds groups of three lines (`id`; the hole matrix as `p q s` triples,
  row-major; the node stream).  Each group is added as in the Corner loader: `Base.c<id>.data`,
  `Base.c<id>.chk : chunkCheck Pr 1000 M data = true := Eq.refl true` (kernel evaluation only),
  `Base.c<id> : ChunkOK Pr 1000 M`.
* `zone_asm Base Pr "file"`: top file (lines: header; region; nregion; top stream; nholes; one matrix per hole).
  Adds the hole list `Base.h<j>`, `HolesOK` proofs from the chunk theorems `Base.c<j>`, `Base.topchk`, and
  `Base.top : TopHolesOK Pr 1000`.

Nothing is trusted: the kernel checks the types of the added theorems.  No `decide`, no `native_decide`.
-/

open Lean Elab Command

namespace Delta5.WorstTime.LoadZ

def natE (n : Nat) : Expr := mkRawNatLit n
def listT : Expr := mkApp (mkConst ``List [0]) (mkConst ``Nat)
def nilE : Expr := mkApp (mkConst ``List.nil [0]) (mkConst ``Nat)
def listE (xs : Array Nat) (tail : Expr) : Expr :=
  xs.foldr (fun x t => mkApp3 (mkConst ``List.cons [0]) (mkConst ``Nat) (natE x) t) tail

def addDef (n : Name) (ty v : Expr) : CoreM Unit :=
  addDecl <| Declaration.defnDecl
    { name := n, levelParams := [], type := ty, value := v, hints := .abbrev, safety := .safe }

def addThm (n : Name) (ty v : Expr) : CoreM Unit :=
  addDecl <| Declaration.thmDecl { name := n, levelParams := [], type := ty, value := v }

def addList (n : Name) (xs : Array Nat) (chunk : Nat := 4096) : CoreM Unit := do
  let nch := max 1 ((xs.size + chunk - 1) / chunk)
  let mut tail := nilE
  for c in (List.range nch).reverse do
    let part := xs.extract (c * chunk) ((c + 1) * chunk)
    let nm := if c == 0 then n else n.str s!"c{c}"
    addDef nm listT (listE part tail)
    tail := mkConst nm

def nums (s : String) : Array Nat :=
  (s.splitOn " ").foldl (fun acc w => match w.trim.toNat? with | some v => acc.push v | none => acc) #[]

def bdT : Expr := mkConst ``Delta5.WorstTime.Zone.Bd
def matT : Expr := mkApp (mkConst ``List [0]) bdT
def matListT : Expr := mkApp (mkConst ``List [0]) matT

def bdE (p q s : Nat) : Expr :=
  mkApp3 (mkConst ``Delta5.WorstTime.Zone.Bd.mk) (natE p) (natE q)
    (mkConst (if s == 0 then ``Bool.false else ``Bool.true))

def matE (flat : Array Nat) : Expr := Id.run do
  let k := flat.size / 3
  let mut e := mkApp (mkConst ``List.nil [0]) bdT
  for jj in [0:k] do
    let j := k - 1 - jj
    e := mkApp3 (mkConst ``List.cons [0]) bdT (bdE flat[3*j]! flat[3*j+1]! flat[3*j+2]!) e
  return e

def eqTrue (e : Expr) : Expr := mkApp3 (mkConst ``Eq [1]) (mkConst ``Bool) e (mkConst ``Bool.true)
def reflTrue : Expr := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)

def fuelE : Expr := natE 1000

def chunkChk (pr M d : Expr) : Expr :=
  mkAppN (mkConst ``Delta5.WorstTime.Zone.chunkCheck) #[pr, fuelE, M, d]

def addChunk (pr : Expr) (n : Name) (M : Expr) (s : Array Nat) : CoreM Unit := do
  let dataN := n.str "data"
  addList dataN s
  addThm (n.str "chk") (eqTrue (chunkChk pr M (mkConst dataN))) reflTrue
  let pred := Expr.lam `s listT (eqTrue (chunkChk pr M (mkBVar 0))) BinderInfo.default
  let stmt := mkAppN (mkConst ``Delta5.WorstTime.Zone.ChunkOK) #[pr, fuelE, M]
  let pf := mkAppN (mkConst ``Exists.intro [1]) #[listT, pred, mkConst dataN, mkConst (n.str "chk")]
  addThm n stmt pf

syntax (name := zoneParts) "zone_parts " ident ident str : command

@[command_elab zoneParts] def elabParts : CommandElab := fun stx => do
  let base := stx[1].getId
  let pr := mkConst stx[2].getId
  let txt ← IO.FS.readFile stx[3].isStrLit?.get!
  let ls := (txt.splitOn "\n").toArray
  let mut i := 0
  let mut cnt := 0
  let mut tot := 0
  while i + 2 < ls.size do
    let id := (nums ls[i]!)[0]!
    let M := matE (nums ls[i+1]!)
    let s := nums ls[i+2]!
    let t0 ← IO.monoMsNow
    liftCoreM <| addChunk pr (base.str s!"c{id}") M s
    let t1 ← IO.monoMsNow
    logInfo m!"chunk {base}.c{id}: {s.size} tokens, {t1 - t0} ms"
    cnt := cnt + 1
    tot := tot + s.size
    i := i + 3
  logInfo m!"zone_parts {base}: {cnt} chunks, {tot} tokens"

syntax (name := zoneAsm) "zone_asm " ident ident str : command

@[command_elab zoneAsm] def elabAsm : CommandElab := fun stx => do
  let base := stx[1].getId
  let pr := mkConst stx[2].getId
  let txt ← IO.FS.readFile stx[3].isStrLit?.get!
  let ls := (txt.splitOn "\n").toArray
  let s := nums ls[3]!
  let nh := (nums ls[4]!)[0]!
  let dataN := base.str "topdata"
  liftCoreM <| addList dataN s
  let hN (j : Nat) : Name := base.str s!"h{j}"
  let kN (j : Nat) : Name := base.str s!"hok{j}"
  let holesOK (l : Expr) : Expr :=
    mkAppN (mkConst ``Delta5.WorstTime.Zone.HolesOK) #[pr, fuelE, l]
  liftCoreM <| addDef (hN nh) matListT (mkApp (mkConst ``List.nil [0]) matT)
  liftCoreM <| addThm (kN nh) (holesOK (mkConst (hN nh))) (mkConst ``True.intro)
  for jj in [0:nh] do
    let j := nh - 1 - jj
    let M := matE (nums ls[5 + j]!)
    liftCoreM <| addDef (hN j) matListT
      (mkApp3 (mkConst ``List.cons [0]) matT M (mkConst (hN (j + 1))))
    let ck := mkAppN (mkConst ``Delta5.WorstTime.Zone.ChunkOK) #[pr, fuelE, M]
    let pf := mkAppN (mkConst ``And.intro) #[ck, holesOK (mkConst (hN (j + 1))), mkConst (base.str s!"c{j}"), mkConst (kN (j + 1))]
    liftCoreM <| addThm (kN j) (holesOK (mkConst (hN j))) pf
  let topChk (h : Expr) (dd : Expr) : Expr :=
    mkAppN (mkConst ``Delta5.WorstTime.Zone.topCheck) #[pr, fuelE, h, dd]
  liftCoreM <| addThm (base.str "topchk") (eqTrue (topChk (mkConst (hN 0)) (mkConst dataN))) reflTrue
  let innerPred :=
    Expr.lam `H matListT (mkApp2 (mkConst ``And) (eqTrue (topChk (mkBVar 0) (mkConst dataN))) (holesOK (mkBVar 0))) BinderInfo.default
  let andPf := mkAppN (mkConst ``And.intro)
    #[eqTrue (topChk (mkConst (hN 0)) (mkConst dataN)), holesOK (mkConst (hN 0)), mkConst (base.str "topchk"), mkConst (kN 0)]
  let inner := mkAppN (mkConst ``Exists.intro [1]) #[matListT, innerPred, mkConst (hN 0), andPf]
  let outerPred := Expr.lam `s listT
    (mkApp2 (mkConst ``Exists [1]) matListT
      (Expr.lam `H matListT (mkApp2 (mkConst ``And) (eqTrue (topChk (mkBVar 0) (mkBVar 1))) (holesOK (mkBVar 0))) BinderInfo.default))
    BinderInfo.default
  let pf := mkAppN (mkConst ``Exists.intro [1]) #[listT, outerPred, mkConst dataN, inner]
  let stmt := mkAppN (mkConst ``Delta5.WorstTime.Zone.TopHolesOK) #[pr, fuelE]
  liftCoreM <| addThm (base.str "top") stmt pf
  logInfo m!"zone_asm {base}: {nh} holes, {s.size} top tokens, assembled"

end Delta5.WorstTime.LoadZ
