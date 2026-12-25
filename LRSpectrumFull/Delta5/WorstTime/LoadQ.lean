import Lean
import LRSpectrumFull.Delta5.WorstTime.RunQ
import LRSpectrumFull.Delta5.WorstTime.LoadZ

/-! Split assembly loader (untrusted metaprogramming; the kernel checks every type).
`zone_holesQ Base Pr "topfile" "ordfile" a b`: defines the hole list suffixes `Base.h<j>` and proofs
`Base.hok<j> : HolesOK Pr 1000 (Base.h<j>)` for `a ≤ j < b` from the chunk theorems `Base.c<j>`
(when `b` is the number of holes it also defines the empty list `h<b>`).
`zone_topQ Base Pr "topfile"`: the top stream and `Base.top : TopHolesOKQ Pr 1000`.
Splitting over several modules bounds the memory. -/

open Lean Elab Command

namespace Delta5.WorstTime.LoadZ

syntax (name := zoneHolesQ) "zone_holesQ " ident ident str str num num : command

@[command_elab zoneHolesQ] def elabHolesQ : CommandElab := fun stx => do
  let base := stx[1].getId
  let pr := mkConst stx[2].getId
  let txt ← IO.FS.readFile stx[3].isStrLit?.get!
  let ordtxt ← IO.FS.readFile stx[4].isStrLit?.get!
  let ord := nums ordtxt
  let a := stx[5].isNatLit?.get!
  let b := stx[6].isNatLit?.get!
  let ls := (txt.splitOn "\n").toArray
  let nh := (nums ls[4]!)[0]!
  let hN (j : Nat) : Name := base.str s!"h{j}"
  let kN (j : Nat) : Name := base.str s!"hok{j}"
  let holesOK (l : Expr) : Expr :=
    mkAppN (mkConst ``Delta5.WorstTime.Zone.HolesOK) #[pr, fuelE, l]
  if b == nh then
    liftCoreM <| addDef (hN nh) matListT (mkApp (mkConst ``List.nil [0]) matT)
    liftCoreM <| addThm (kN nh) (holesOK (mkConst (hN nh))) (mkConst ``True.intro)
  for jj in [0:(b - a)] do
    let j := b - 1 - jj
    let M := matE (nums ls[5 + j]!)
    liftCoreM <| addDef (hN j) matListT
      (mkApp3 (mkConst ``List.cons [0]) matT M (mkConst (hN (j + 1))))
    let ck := mkAppN (mkConst ``Delta5.WorstTime.Zone.ChunkOK) #[pr, fuelE, M]
    let pf := mkAppN (mkConst ``And.intro) #[ck, holesOK (mkConst (hN (j + 1))), mkConst (base.str s!"c{ord[j]!}"), mkConst (kN (j + 1))]
    liftCoreM <| addThm (kN j) (holesOK (mkConst (hN j))) pf
  logInfo m!"zone_holesQ {base}: holes {a}..{b} of {nh}"

syntax (name := zoneTopQ) "zone_topQ " ident ident str : command

@[command_elab zoneTopQ] def elabTopQ : CommandElab := fun stx => do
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
  let topChk (h : Expr) (dd : Expr) : Expr :=
    mkAppN (mkConst ``Delta5.WorstTime.Zone.topCheckQ) #[pr, fuelE, h, dd]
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
  let stmt := mkAppN (mkConst ``Delta5.WorstTime.Zone.TopHolesOKQ) #[pr, fuelE]
  liftCoreM <| addThm (base.str "top") stmt pf
  logInfo m!"zone_topQ {base}: {nh} holes, {s.size} top tokens, assembled"

end Delta5.WorstTime.LoadZ
