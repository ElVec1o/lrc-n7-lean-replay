import Lean
import LRSpectrumFull.Delta5.WorstTime.PhaseR
import LRSpectrumFull.Delta5.WorstTime.LoadP

/-! Loader for hierarchical phase certificates (untrusted metaprogramming; the kernel checks every type).

`phase_pieces Base Cfg "pcsfile" "chfile" a b`: for pieces `p ∈ [a,b)` (groups of five lines: `id level`; `lo`; `hi`;
stream; holes `kind id ...`, kind 0 = chunk `Base.c<id>`, kind 1 = piece `Base.q<id>`) adds
`Base.q<p> : Cov Cfg 1000 level (lo, hi)`.
`phase_rootR Base Cfg "topfile" "ordfile" "pcsfile"`: adds `Base.top : TopCovP Cfg 1000 L lo hi`. -/

open Lean Elab Command
open Delta5.WorstTime.LoadZ Delta5.WorstTime.LoadP

namespace Delta5.WorstTime.LoadPR

def pc (s : String) : Expr :=
  mkConst (Name.str (Name.str (Name.str (Name.str .anonymous "Delta5") "WorstTime") "Phase") s)

def pairE (lo hi : Expr) : Expr := mkApp4 (mkConst ``Prod.mk [0, 0]) listT listT lo hi

def covPE (cfg : Expr) (d : Nat) : Expr := mkApp3 (pc "Cov") cfg fuelE (natE d)

def addHoleListP (cfg : Expr) (nm : Name) (d : Nat) (holes : Array (Expr × Expr × Nat)) : CoreM Unit := do
  let m := holes.size
  let hN (j : Nat) : Name := nm.str s!"h{j}"
  let aN (j : Nat) : Name := nm.str s!"a{j}"
  let P := covPE cfg d
  let allP (l : Expr) : Expr := mkApp2 (pc "AllPP") P l
  addDef (hN m) holesT (mkApp (mkConst ``List.nil [0]) pairT)
  addThm (aN m) (allP (mkConst (hN m))) (mkApp (pc "allPP_nil") P)
  for jj in [0:m] do
    let j := m - 1 - jj
    let (pr, prf, e) := holes[j]!
    addDef (hN j) holesT (mkApp3 (mkConst ``List.cons [0]) pairT pr (mkConst (hN (j + 1))))
    let up := mkAppN (pc "cov_up") #[cfg, fuelE, natE e, pr, prf, natE (d - e)]
    addThm (aN j) (allP (mkConst (hN j)))
      (mkAppN (pc "allPP_cons") #[P, pr, mkConst (hN (j + 1)), up, mkConst (aN (j + 1))])

syntax (name := phasePieces) "phase_pieces " ident ident str str num num : command

@[command_elab phasePieces] def elabPhasePieces : CommandElab := fun stx => do
  let base := stx[1].getId
  let cfg := mkConst stx[2].getId
  let pcs := ((← IO.FS.readFile stx[3].isStrLit?.get!).splitOn "\n").toArray
  let chs := ((← IO.FS.readFile stx[4].isStrLit?.get!).splitOn "\n").toArray
  let a := stx[5].isNatLit?.get!
  let b := stx[6].isNatLit?.get!
  let grp (p : Nat) (k : Nat) : String := pcs[1 + 5 * p + k]!
  let lvlOf (p : Nat) : Nat := (nums (grp p 0))[1]!
  let loE (p : Nat) : Expr := listE (nums (grp p 1)) nilE
  let hiE (p : Nat) : Expr := listE (nums (grp p 2)) nilE
  for p in [a:b] do
    let lvl := lvlOf p
    let d := lvl - 1
    let hs := nums (grp p 4)
    let mut holes : Array (Expr × Expr × Nat) := #[]
    for t in [0:hs.size / 2] do
      let k := hs[2 * t]!
      let id := hs[2 * t + 1]!
      if k == 0 then
        let lo := listE (nums chs[1 + 2 * id]!) nilE
        let hi := listE (nums chs[2 + 2 * id]!) nilE
        holes := holes.push (pairE lo hi, mkConst (base.str s!"c{id}"), 0)
      else
        holes := holes.push (pairE (loE id) (hiE id), mkConst (base.str s!"q{id}"), lvlOf id)
    let nm := base.str s!"q{p}"
    liftCoreM <| addHoleListP cfg (nm.str "L") d holes
    let dataN := nm.str "data"
    liftCoreM <| addList dataN (nums (grp p 3))
    let h0 := mkConst ((nm.str "L").str "h0")
    let chkTy := eqTrue (mkAppN (pc "subCheckP") #[cfg, fuelE, loE p, hiE p, h0, mkConst dataN])
    liftCoreM <| addThm (nm.str "chk") chkTy reflTrue
    liftCoreM <| addThm nm (mkApp (covPE cfg lvl) (pairE (loE p) (hiE p)))
      (mkAppN (pc "cov_of_sub") #[cfg, fuelE, natE d, loE p, hiE p, mkConst dataN, h0, mkConst (nm.str "chk"),
        mkConst ((nm.str "L").str "a0")])
  logInfo m!"phase_pieces {base}: pieces {a}..{b}"

syntax (name := phaseRootR) "phase_rootR " ident ident str str str : command

@[command_elab phaseRootR] def elabPhaseRootR : CommandElab := fun stx => do
  let base := stx[1].getId
  let cfg := mkConst stx[2].getId
  let ls := ((← IO.FS.readFile stx[3].isStrLit?.get!).splitOn "\n").toArray
  let ord := nums (← IO.FS.readFile stx[4].isStrLit?.get!)
  let pcs := ((← IO.FS.readFile stx[5].isStrLit?.get!).splitOn "\n").toArray
  let lvlOf (p : Nat) : Nat := (nums pcs[1 + 5 * p]!)[1]!
  let rlo := listE (nums ls[1]!) nilE
  let rhi := listE (nums ls[2]!) nilE
  let L := ord[0]!
  let s := nums ls[3]!
  let nh := (nums ls[4]!)[0]!
  let mut holes : Array (Expr × Expr × Nat) := #[]
  for j in [0:nh] do
    let k := ord[1 + 2 * j]!
    let id := ord[2 + 2 * j]!
    let pr := pairE (listE (nums ls[5 + 2 * j]!) nilE) (listE (nums ls[6 + 2 * j]!) nilE)
    if k == 0 then holes := holes.push (pr, mkConst (base.str s!"c{id}"), 0)
    else holes := holes.push (pr, mkConst (base.str s!"q{id}"), lvlOf id)
  let nm := base.str "R"
  liftCoreM <| addHoleListP cfg nm L holes
  let dataN := base.str "topdata"
  liftCoreM <| addList dataN s
  let h0 := mkConst (nm.str "h0")
  let chkTy := eqTrue (mkAppN (pc "topCheckQP") #[cfg, fuelE, rlo, rhi, h0, mkConst dataN])
  liftCoreM <| addThm (base.str "topchk") chkTy reflTrue
  liftCoreM <| addThm (base.str "top") (mkAppN (pc "TopCovP") #[cfg, fuelE, natE L, rlo, rhi])
    (mkAppN (pc "top_cov") #[cfg, fuelE, natE L, rlo, rhi, mkConst dataN, h0, mkConst (base.str "topchk"),
      mkConst (nm.str "a0")])
  logInfo m!"phase_rootR {base}: {nh} root holes, level {L}, assembled"

end Delta5.WorstTime.LoadPR
