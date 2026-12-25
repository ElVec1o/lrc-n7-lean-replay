import Lean
import LRSpectrumFull.Delta5.WorstTime.RunR
import LRSpectrumFull.Delta5.WorstTime.LoadZ

/-! Loader for hierarchical certificates (untrusted metaprogramming; the kernel checks every type).

`zone_pieces Base Pr "pcsfile" "chfile" a b`: for the pieces `p ∈ [a,b)` (groups of four lines: `id level`; the zone
matrix; the node stream; the holes `kind id ...`, kind 0 = chunk `Base.c<id>`, kind 1 = piece `Base.q<id>`),
adds `Base.q<p> : Cov Pr 1000 level M`.
`zone_rootR Base Pr "topfile" "ordfile"`: adds `Base.top : TopCov Pr 1000 L`. -/

open Lean Elab Command

namespace Delta5.WorstTime.LoadZ

def zc (s : String) : Expr := mkConst (Name.str (Name.str (Name.str (Name.str .anonymous "Delta5") "WorstTime") "Zone") s)

def covE (pr : Expr) (d : Nat) : Expr := mkApp3 (zc "Cov") pr fuelE (natE d)

/-- Hole-list definitions `nm.h<j>` and proofs `nm.a<j> : AllP (Cov d) (nm.h<j>)`; `holes[j] = (matrix, proof, level e)`
with `proof : Cov e M`. -/
def addHoleList (pr : Expr) (nm : Name) (d : Nat) (holes : Array (Expr × Expr × Nat)) : CoreM Unit := do
  let m := holes.size
  let hN (j : Nat) : Name := nm.str s!"h{j}"
  let aN (j : Nat) : Name := nm.str s!"a{j}"
  let P := covE pr d
  let allP (l : Expr) : Expr := mkApp2 (zc "AllP") P l
  addDef (hN m) matListT (mkApp (mkConst ``List.nil [0]) matT)
  addThm (aN m) (allP (mkConst (hN m))) (mkApp (zc "allP_nil") P)
  for jj in [0:m] do
    let j := m - 1 - jj
    let (M, prf, e) := holes[j]!
    addDef (hN j) matListT (mkApp3 (mkConst ``List.cons [0]) matT M (mkConst (hN (j + 1))))
    let up := mkAppN (zc "cov_up") #[pr, fuelE, natE e, M, prf, natE (d - e)]
    addThm (aN j) (allP (mkConst (hN j)))
      (mkAppN (zc "allP_cons") #[P, M, mkConst (hN (j + 1)), up, mkConst (aN (j + 1))])

syntax (name := zonePieces) "zone_pieces " ident ident str str num num : command

@[command_elab zonePieces] def elabPieces : CommandElab := fun stx => do
  let base := stx[1].getId
  let pr := mkConst stx[2].getId
  let pcs := ((← IO.FS.readFile stx[3].isStrLit?.get!).splitOn "\n").toArray
  let chs := ((← IO.FS.readFile stx[4].isStrLit?.get!).splitOn "\n").toArray
  let a := stx[5].isNatLit?.get!
  let b := stx[6].isNatLit?.get!
  let grp (p : Nat) (k : Nat) : String := pcs[1 + 4 * p + k]!
  let lvlOf (p : Nat) : Nat := (nums (grp p 0))[1]!
  let m0 (p : Nat) : Expr := matE (nums (grp p 1))
  for p in [a:b] do
    let lvl := lvlOf p
    let d := lvl - 1
    let hs := nums (grp p 3)
    let mut holes : Array (Expr × Expr × Nat) := #[]
    for t in [0:hs.size / 2] do
      let k := hs[2 * t]!
      let id := hs[2 * t + 1]!
      if k == 0 then
        holes := holes.push (matE (nums chs[1 + id]!), mkConst (base.str s!"c{id}"), 0)
      else
        holes := holes.push (m0 id, mkConst (base.str s!"q{id}"), lvlOf id)
    let nm := base.str s!"q{p}"
    liftCoreM <| addHoleList pr (nm.str "L") d holes
    let dataN := nm.str "data"
    liftCoreM <| addList dataN (nums (grp p 2))
    let h0 := mkConst ((nm.str "L").str "h0")
    let chkTy := eqTrue (mkAppN (zc "subCheck") #[pr, fuelE, m0 p, h0, mkConst dataN])
    liftCoreM <| addThm (nm.str "chk") chkTy reflTrue
    liftCoreM <| addThm nm (covE pr lvl |> fun f => mkApp f (m0 p))
      (mkAppN (zc "cov_of_sub") #[pr, fuelE, natE d, m0 p, mkConst dataN, h0, mkConst (nm.str "chk"),
        mkConst ((nm.str "L").str "a0")])
  logInfo m!"zone_pieces {base}: pieces {a}..{b}"

syntax (name := zoneRootR) "zone_rootR " ident ident str str str : command

@[command_elab zoneRootR] def elabRootR : CommandElab := fun stx => do
  let base := stx[1].getId
  let pr := mkConst stx[2].getId
  let ls := ((← IO.FS.readFile stx[3].isStrLit?.get!).splitOn "\n").toArray
  let ord := nums (← IO.FS.readFile stx[4].isStrLit?.get!)
  let pcs := ((← IO.FS.readFile stx[5].isStrLit?.get!).splitOn "\n").toArray
  let lvlOf (p : Nat) : Nat := (nums pcs[1 + 4 * p]!)[1]!
  let L := ord[0]!
  let s := nums ls[3]!
  let nh := (nums ls[4]!)[0]!
  let mut holes : Array (Expr × Expr × Nat) := #[]
  for j in [0:nh] do
    let k := ord[1 + 2 * j]!
    let id := ord[2 + 2 * j]!
    let M := matE (nums ls[5 + j]!)
    if k == 0 then holes := holes.push (M, mkConst (base.str s!"c{id}"), 0)
    else holes := holes.push (M, mkConst (base.str s!"q{id}"), lvlOf id)
  let nm := base.str "R"
  liftCoreM <| addHoleList pr nm L holes
  let dataN := base.str "topdata"
  liftCoreM <| addList dataN s
  let h0 := mkConst (nm.str "h0")
  let chkTy := eqTrue (mkAppN (zc "topCheckQ") #[pr, fuelE, h0, mkConst dataN])
  liftCoreM <| addThm (base.str "topchk") chkTy reflTrue
  liftCoreM <| addThm (base.str "top") (mkAppN (zc "TopCov") #[pr, fuelE, natE L])
    (mkAppN (zc "top_cov") #[pr, fuelE, natE L, mkConst dataN, h0, mkConst (base.str "topchk"), mkConst (nm.str "a0")])
  logInfo m!"zone_rootR {base}: {nh} root holes, level {L}, assembled"

end Delta5.WorstTime.LoadZ
