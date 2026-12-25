import Lean
import LRSpectrumFull.Delta5.WorstTime.RunI
import LRSpectrumFull.Delta5.WorstTime.LoadZ

/-! Assembly loader for indexed holes (untrusted metaprogramming; the kernel checks all types):
`zone_asmI Base Pr "topfile"` as `zone_asm` but proves `Base.top : TopHolesOKI Pr 1000` using `topCheckI`. -/

open Lean Elab Command

namespace Delta5.WorstTime.LoadZ

syntax (name := zoneAsmI) "zone_asmI " ident ident str : command

@[command_elab zoneAsmI] def elabAsmI : CommandElab := fun stx => do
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
    mkAppN (mkConst ``Delta5.WorstTime.Zone.topCheckI) #[pr, fuelE, h, dd]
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
  let stmt := mkAppN (mkConst ``Delta5.WorstTime.Zone.TopHolesOKI) #[pr, fuelE]
  liftCoreM <| addThm (base.str "top") stmt pf
  logInfo m!"zone_asmI {base}: {nh} holes, {s.size} top tokens, assembled"

end Delta5.WorstTime.LoadZ
