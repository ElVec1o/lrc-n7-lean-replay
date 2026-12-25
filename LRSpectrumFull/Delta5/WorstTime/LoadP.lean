import Lean
import LRSpectrumFull.Delta5.WorstTime.PhaseH
import LRSpectrumFull.Delta5.WorstTime.LoadZ

/-!
# Phase certificate loader (untrusted)

* `phase_parts Base Cfg "file"`: groups of four lines (`id`; `lo`; `hi`; stream); each group adds
  `Base.c<id>.data`, `Base.c<id>.chk : chunkCheckP Cfg 1000 lo hi data = true := Eq.refl true` and
  `Base.c<id> : ChunkOKP Cfg 1000 lo hi`.
* `phase_asm Base Cfg "file"`: top file (`D NF M`; root `lo`; root `hi`; top stream; `nholes`; per hole `lo` and `hi`).
  Adds the hole list, the `HolesOKP` proofs, `Base.topchk`, and `Base.top : TopHolesOKP Cfg 1000 lo hi`.
Nothing is trusted: the kernel checks the types of the added theorems.
-/

open Lean Elab Command
open Delta5.WorstTime.LoadZ

namespace Delta5.WorstTime.LoadP

def pairT : Expr := mkApp2 (mkConst ``Prod [0, 0]) listT listT
def holesT : Expr := mkApp (mkConst ``List [0]) pairT

def chunkChkP (cfg lo hi d : Expr) : Expr :=
  mkAppN (mkConst ``Delta5.WorstTime.Phase.chunkCheckP) #[cfg, fuelE, lo, hi, d]

def addChunkP (cfg : Expr) (n : Name) (lo hi : Expr) (s : Array Nat) : CoreM Unit := do
  let dataN := n.str "data"
  addList dataN s
  addThm (n.str "chk") (eqTrue (chunkChkP cfg lo hi (mkConst dataN))) reflTrue
  let pred := Expr.lam `s listT (eqTrue (chunkChkP cfg lo hi (mkBVar 0))) BinderInfo.default
  let stmt := mkAppN (mkConst ``Delta5.WorstTime.Phase.ChunkOKP) #[cfg, fuelE, lo, hi]
  let pf := mkAppN (mkConst ``Exists.intro [1]) #[listT, pred, mkConst dataN, mkConst (n.str "chk")]
  addThm n stmt pf

syntax (name := phaseParts) "phase_parts " ident ident str : command

@[command_elab phaseParts] def elabPhaseParts : CommandElab := fun stx => do
  let base := stx[1].getId
  let cfg := mkConst stx[2].getId
  let txt ← IO.FS.readFile stx[3].isStrLit?.get!
  let ls := (txt.splitOn "\n").toArray
  let mut i := 0
  let mut cnt := 0
  let mut tot := 0
  while i + 3 < ls.size do
    let id := (nums ls[i]!)[0]!
    let lo := listE (nums ls[i+1]!) nilE
    let hi := listE (nums ls[i+2]!) nilE
    let s := nums ls[i+3]!
    let t0 ← IO.monoMsNow
    liftCoreM <| addChunkP cfg (base.str s!"c{id}") lo hi s
    let t1 ← IO.monoMsNow
    logInfo m!"chunk {base}.c{id}: {s.size} tokens, {t1 - t0} ms"
    cnt := cnt + 1
    tot := tot + s.size
    i := i + 4
  logInfo m!"phase_parts {base}: {cnt} chunks, {tot} tokens"

syntax (name := phaseAsm) "phase_asm " ident ident str : command

@[command_elab phaseAsm] def elabPhaseAsm : CommandElab := fun stx => do
  let base := stx[1].getId
  let cfg := mkConst stx[2].getId
  let txt ← IO.FS.readFile stx[3].isStrLit?.get!
  let ls := (txt.splitOn "\n").toArray
  let rlo := listE (nums ls[1]!) nilE
  let rhi := listE (nums ls[2]!) nilE
  let s := nums ls[3]!
  let nh := (nums ls[4]!)[0]!
  let dataN := base.str "topdata"
  liftCoreM <| addList dataN s
  let hN (j : Nat) : Name := base.str s!"h{j}"
  let kN (j : Nat) : Name := base.str s!"hok{j}"
  let holesOK (l : Expr) : Expr :=
    mkAppN (mkConst ``Delta5.WorstTime.Phase.HolesOKP) #[cfg, fuelE, l]
  liftCoreM <| addDef (hN nh) holesT (mkApp (mkConst ``List.nil [0]) pairT)
  liftCoreM <| addThm (kN nh) (holesOK (mkConst (hN nh))) (mkConst ``True.intro)
  for jj in [0:nh] do
    let j := nh - 1 - jj
    let lo := listE (nums ls[5 + 2 * j]!) nilE
    let hi := listE (nums ls[6 + 2 * j]!) nilE
    let pair := mkApp4 (mkConst ``Prod.mk [0, 0]) listT listT lo hi
    liftCoreM <| addDef (hN j) holesT (mkApp3 (mkConst ``List.cons [0]) pairT pair (mkConst (hN (j + 1))))
    let ck := mkAppN (mkConst ``Delta5.WorstTime.Phase.ChunkOKP) #[cfg, fuelE, lo, hi]
    let pf := mkAppN (mkConst ``And.intro) #[ck, holesOK (mkConst (hN (j + 1))), mkConst (base.str s!"c{j}"), mkConst (kN (j + 1))]
    liftCoreM <| addThm (kN j) (holesOK (mkConst (hN j))) pf
  let topChk (h : Expr) (dd : Expr) : Expr :=
    mkAppN (mkConst ``Delta5.WorstTime.Phase.topCheckP) #[cfg, fuelE, rlo, rhi, h, dd]
  liftCoreM <| addThm (base.str "topchk") (eqTrue (topChk (mkConst (hN 0)) (mkConst dataN))) reflTrue
  let innerPred :=
    Expr.lam `H holesT (mkApp2 (mkConst ``And) (eqTrue (topChk (mkBVar 0) (mkConst dataN))) (holesOK (mkBVar 0))) BinderInfo.default
  let andPf := mkAppN (mkConst ``And.intro)
    #[eqTrue (topChk (mkConst (hN 0)) (mkConst dataN)), holesOK (mkConst (hN 0)), mkConst (base.str "topchk"), mkConst (kN 0)]
  let inner := mkAppN (mkConst ``Exists.intro [1]) #[holesT, innerPred, mkConst (hN 0), andPf]
  let outerPred := Expr.lam `s listT
    (mkApp2 (mkConst ``Exists [1]) holesT
      (Expr.lam `H holesT (mkApp2 (mkConst ``And) (eqTrue (topChk (mkBVar 0) (mkBVar 1))) (holesOK (mkBVar 0))) BinderInfo.default))
    BinderInfo.default
  let pf := mkAppN (mkConst ``Exists.intro [1]) #[listT, outerPred, mkConst dataN, inner]
  let stmt := mkAppN (mkConst ``Delta5.WorstTime.Phase.TopHolesOKP) #[cfg, fuelE, rlo, rhi]
  liftCoreM <| addThm (base.str "top") stmt pf
  logInfo m!"phase_asm {base}: {nh} holes, {s.size} top tokens, assembled"

end Delta5.WorstTime.LoadP
