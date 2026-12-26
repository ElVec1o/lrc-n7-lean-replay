import Lean
import LRSpectrumFull.Delta5.K5.StFast.Dec

/-!
# StFast.Load: untrusted native loader for the compact bundle format `SFB1` (LEAN_STLOAD)

Reads a binary file written by the Rust tool `stfast emitbin` and adds, WITHOUT the elaborator and without
one `Expr` per token:

* `pfx.cells : List (List (List Int)) := decCells m w cellCodes` (one `Nat` literal per cell),
* `pfx.ds    : List (List Nat) := [decN w₀ c₀ n₀, …]` (one `Nat` literal per slice),
* `pfx.ok    : allB S G gme pfx.cells lo pfx.ds = true`   (proof `Eq.refl true`, checked by the kernel),
* `pfx.len   : pfx.ds.length = number of slices`.

The loader is untrusted: what is proved is the TYPE of `pfx.ok`, whatever the data.
-/

open Lean Elab Command Meta

namespace Delta5.K5.StFast.Load

partial def leb (b : ByteArray) (p : Nat) (acc : Nat := 0) (sh : Nat := 0) : Nat × Nat :=
  let c := b.get! p
  let acc := acc + ((c.toNat % 128) <<< sh)
  if c < 128 then (acc, p + 1) else leb b (p + 1) acc (sh + 7)

/-- little-endian `n` bytes from `lo`, divide and conquer so that every step is one GMP operation -/
partial def natOfBytes (b : ByteArray) (lo n : Nat) : Nat :=
  if n ≤ 8 then Id.run do
    let mut acc := 0
    for i in [0:n] do acc := acc ||| ((b.get! (lo + i)).toNat <<< (8 * i))
    return acc
  else
    let h := n / 2
    natOfBytes b lo h ||| (natOfBytes b (lo + h) (n - h) <<< (8 * h))

def natE (n : Nat) : Expr := mkRawNatLit n

def addDef (n : Name) (ty v : Expr) : CommandElabM Unit :=
  liftCoreM <| addDecl <| Declaration.defnDecl
    { name := n, levelParams := [], type := ty, value := v, hints := .abbrev, safety := .safe }

def listE (lvl : Level) (ty : Expr) (xs : Array Expr) : Expr :=
  xs.foldr (fun x t => mkApp3 (mkConst ``List.cons [lvl]) ty x t) (mkApp (mkConst ``List.nil [lvl]) ty)

syntax (name := stfLoad) "stf_load " ident str ident ident num (num)? : command

@[command_elab stfLoad] def elabLoad : CommandElab := fun stx => do
  let pfx := stx[1].getId
  let path := stx[2].isStrLit?.get!
  let S := mkConst (← liftCoreM <| realizeGlobalConstNoOverload stx[3])
  let G := mkConst (← liftCoreM <| realizeGlobalConstNoOverload stx[4])
  let gme := stx[5].isNatLit?.get!
  let b ← IO.FS.readBinFile path
  let mut p := 0
  let (magic, p1) := leb b p; p := p1
  if magic != 0x53464231 then throwError "bad magic"
  let (m, p1) := leb b p; p := p1
  let (cb, p1) := leb b p; p := p1
  let (nc, p1) := leb b p; p := p1
  let t0 ← IO.monoMsNow
  let mut cellCodes : Array Expr := #[]
  let natTy := mkConst ``Nat
  let pairTy := mkApp2 (mkConst ``Prod [0, 0]) natTy natTy
  for _ in [0:nc] do
    let (nr, q) := leb b p; p := q
    let nb := nr * m * cb
    let code := natOfBytes b p nb
    p := p + nb
    cellCodes := cellCodes.push (mkApp4 (mkConst ``Prod.mk [0, 0]) natTy natTy (natE nr) (natE code))
  let cellsTy := mkApp (mkConst ``List [0]) (mkApp (mkConst ``List [0]) (mkApp (mkConst ``List [0]) (mkConst ``Int)))
  let ccE := listE 0 pairTy cellCodes
  addDef (pfx.str "cells") cellsTy (mkApp3 (mkConst ``Delta5.K5.StFast.decCells) (natE m) (natE (8 * cb)) ccE)
  let (ns, q) := leb b p; p := q
  let (lo, q) := leb b p; p := q
  let lnty := mkApp (mkConst ``List [0]) natTy
  let mut ds : Array Expr := #[]
  for _ in [0:ns] do
    let (wb, q) := leb b p; p := q
    let (nt, q) := leb b p; p := q
    let nb := wb * nt
    let code := natOfBytes b p nb
    p := p + nb
    ds := ds.push (mkApp3 (mkConst ``Delta5.K5.StFast.decN) (natE (8 * wb)) (natE code) (natE nt))
  let dsTy := mkApp (mkConst ``List [0]) lnty
  addDef (pfx.str "ds") dsTy (listE 0 lnty ds)
  let t1 ← IO.monoMsNow
  let mode := if stx[6].isNone then 0 else stx[6][0].isNatLit?.get!
  if mode == 3 then
    logInfo m!"stf_load build only: {t1 - t0} ms"
    return
  if mode == 1 || mode == 2 then
    -- benchmark modes: 1 = force every token of `ds`; 2 = force every cell entry
    let f := if mode == 1 then mkApp (mkConst ``Delta5.K5.StFast.sumDs) (mkConst (pfx.str "ds"))
             else mkApp (mkConst ``Delta5.K5.StFast.sumCells) (mkConst (pfx.str "cells"))
    let ble := fun a b => mkApp2 (mkConst ``Nat.ble) a b
    let succ := mkApp (mkConst ``Nat.succ) f
    let ty := mkApp3 (mkConst ``Eq [1]) (mkConst ``Bool) (ble f succ) (mkConst ``Bool.true)
    let pf := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)
    liftCoreM <| addDecl <| Declaration.thmDecl
      { name := pfx.str "bench", levelParams := [], type := ty, value := pf }
    let t2 ← IO.monoMsNow
    logInfo m!"stf_load bench mode {mode}: {t2 - t1} ms"
    return
  let lhs := mkApp6 (mkConst ``Delta5.K5.StFast.allB) S G (natE gme) (mkConst (pfx.str "cells")) (natE lo) (mkConst (pfx.str "ds"))
  let ty := mkApp3 (mkConst ``Eq [1]) (mkConst ``Bool) lhs (mkConst ``Bool.true)
  let pf := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)
  liftCoreM <| addDecl <| Declaration.thmDecl
    { name := pfx.str "ok", levelParams := [], type := ty, value := pf }
  let t2 ← IO.monoMsNow
  let lenTy := mkApp3 (mkConst ``Eq [1]) natTy (mkApp2 (mkConst ``List.length [0]) lnty (mkConst (pfx.str "ds"))) (natE ns)
  let lenPf := mkApp2 (mkConst ``Eq.refl [1]) natTy (natE ns)
  liftCoreM <| addDecl <| Declaration.thmDecl
    { name := pfx.str "len", levelParams := [], type := lenTy, value := lenPf }
  logInfo m!"stf_load {pfx}: {nc} cells, {ns} slices from {lo}; build {t1 - t0} ms, addDecl ok {t2 - t1} ms"

/-- A long list as a chain of definitions of `chunk` elements each (as in `LoadD9`). -/
def addList (n : Name) (ty : Expr) (xs : Array Expr) (chunk : Nat := 4096) : CommandElabM Unit := do
  let nch := (xs.size + chunk - 1) / chunk
  let lty := mkApp (mkConst ``List [0]) ty
  if nch ≤ 1 then
    addDef n lty (listE 0 ty xs)
    return
  let mut tail := mkApp (mkConst ``List.nil [0]) ty
  for c in (List.range nch).reverse do
    let part := xs.extract (c * chunk) ((c + 1) * chunk)
    let nm := if c == 0 then n else n.str s!"c{c}"
    addDef nm lty (part.foldr (fun x t => mkApp3 (mkConst ``List.cons [0]) ty x t) tail)
    tail := mkConst nm

/-- `stf_flat pfx "file.sfb" S G gme`: same data file, but every token becomes a raw literal in an explicit
list (no in-kernel decoding), cells as in `LoadD9`; adds `pfx.cells`, `pfx.ds`, `pfx.ok`, `pfx.len`, `pfx.lenc`,
`pfx.h0`, `pfx.rootok`.  Untrusted: only the types of those theorems matter. -/
syntax (name := stfFlat) "stf_flat " ident str ident ident num : command

def intE (z : Nat) : Expr :=
  if z % 2 == 0 then mkApp (mkConst ``Int.ofNat) (natE (z / 2))
  else mkApp (mkConst ``Int.negSucc) (natE (z / 2))

@[command_elab stfFlat] def elabFlat : CommandElab := fun stx => do
  let pfx := stx[1].getId
  let path := stx[2].isStrLit?.get!
  let S := mkConst (← liftCoreM <| realizeGlobalConstNoOverload stx[3])
  let G := mkConst (← liftCoreM <| realizeGlobalConstNoOverload stx[4])
  let gme := stx[5].isNatLit?.get!
  let b ← IO.FS.readBinFile path
  let mut p := 0
  let (magic, p1) := leb b p; p := p1
  if magic != 0x53464231 then throwError "bad magic"
  let (m, p1) := leb b p; p := p1
  let (cb, p1) := leb b p; p := p1
  let (nc, p1) := leb b p; p := p1
  let t0 ← IO.monoMsNow
  let natTy := mkConst ``Nat
  let intTy := mkConst ``Int
  let rowTy := mkApp (mkConst ``List [0]) intTy
  let cellTy := mkApp (mkConst ``List [0]) rowTy
  let mut cells : Array Expr := #[]
  for _ in [0:nc] do
    let (nr, q) := leb b p; p := q
    let mut rows : Array Expr := #[]
    for _ in [0:nr] do
      let mut es : Array Expr := #[]
      for _ in [0:m] do
        es := es.push (intE (natOfBytes b p cb)); p := p + cb
      rows := rows.push (listE 0 intTy es)
    cells := cells.push (listE 0 rowTy rows)
  addList (pfx.str "cells") cellTy cells 512
  let (ns, q) := leb b p; p := q
  let (lo, q) := leb b p; p := q
  let lnty := mkApp (mkConst ``List [0]) natTy
  let mut dsE : Array Expr := #[]
  for k in [0:ns] do
    let (wb, q) := leb b p; p := q
    let (nt, q) := leb b p; p := q
    let mut xs : Array Expr := #[]
    for _ in [0:nt] do
      xs := xs.push (natE (natOfBytes b p wb)); p := p + wb
    let dn := pfx.str s!"d{k}"
    addList dn natTy xs
    dsE := dsE.push (mkConst dn)
  addDef (pfx.str "ds") (mkApp (mkConst ``List [0]) lnty) (listE 0 lnty dsE)
  let t1 ← IO.monoMsNow
  let cellsC := mkConst (pfx.str "cells")
  let dsC := mkConst (pfx.str "ds")
  let eqT (ty a b : Expr) := mkApp3 (mkConst ``Eq [1]) ty a b
  let refl (ty a : Expr) := mkApp2 (mkConst ``Eq.refl [1]) ty a
  let boolT := mkConst ``Bool
  let tr := mkConst ``Bool.true
  let lhs := mkApp6 (mkConst ``Delta5.K5.StFast.allB) S G (natE gme) cellsC (natE lo) dsC
  liftCoreM <| addDecl <| Declaration.thmDecl
    { name := pfx.str "ok", levelParams := [], type := eqT boolT lhs tr, value := refl boolT tr }
  let t2 ← IO.monoMsNow
  liftCoreM <| addDecl <| Declaration.thmDecl
    { name := pfx.str "len", levelParams := [], type := eqT natTy (mkApp2 (mkConst ``List.length [0]) lnty dsC) (natE ns),
      value := refl natTy (natE ns) }
  liftCoreM <| addDecl <| Declaration.thmDecl
    { name := pfx.str "lenc", levelParams := [], type := eqT natTy (mkApp2 (mkConst ``List.length [0]) cellTy cellsC) (natE nc),
      value := refl natTy (natE nc) }
  logInfo m!"stf_flat {pfx}: {nc} cells, {ns} slices from {lo}; build {t1 - t0} ms, addDecl ok {t2 - t1} ms"

/-- `stf_cells cname "file.sfb"`: defines `cname : List (List (List Int))` (explicit rows, as in `LoadD9`) and
`cname.len : cname.length = nc`.  The file may hold zero slices. -/
syntax (name := stfCells) "stf_cells " ident str : command

@[command_elab stfCells] def elabCells : CommandElab := fun stx => do
  let cname := stx[1].getId
  let b ← IO.FS.readBinFile stx[2].isStrLit?.get!
  let mut p := 0
  let (magic, p1) := leb b p; p := p1
  if magic != 0x53464231 then throwError "bad magic"
  let (m, p1) := leb b p; p := p1
  let (cb, p1) := leb b p; p := p1
  let (nc, p1) := leb b p; p := p1
  let natTy := mkConst ``Nat
  let intTy := mkConst ``Int
  let rowTy := mkApp (mkConst ``List [0]) intTy
  let cellTy := mkApp (mkConst ``List [0]) rowTy
  let mut cells : Array Expr := #[]
  for _ in [0:nc] do
    let (nr, q) := leb b p; p := q
    let mut rows : Array Expr := #[]
    for _ in [0:nr] do
      let mut es : Array Expr := #[]
      for _ in [0:m] do
        es := es.push (intE (natOfBytes b p cb)); p := p + cb
      rows := rows.push (listE 0 intTy es)
    cells := cells.push (listE 0 rowTy rows)
  addList cname cellTy cells 512
  let ty := mkApp3 (mkConst ``Eq [1]) natTy (mkApp2 (mkConst ``List.length [0]) cellTy (mkConst cname)) (natE nc)
  liftCoreM <| addDecl <| Declaration.thmDecl
    { name := cname.str "len", levelParams := [], type := ty, value := mkApp2 (mkConst ``Eq.refl [1]) natTy (natE nc) }

/-- `stf_group gname "file.sfb" S G gme cells`: the slices of the file (no cells in it) as `gname.ds`, with
`gname.ok : allB S G gme cells lo gname.ds = true` (`lo` read from the file) and `gname.len : gname.ds.length = ns`. -/
syntax (name := stfGroup) "stf_group " ident str ident ident num ident : command

@[command_elab stfGroup] def elabGroup : CommandElab := fun stx => do
  let pfx := stx[1].getId
  let S := mkConst (← liftCoreM <| realizeGlobalConstNoOverload stx[3])
  let G := mkConst (← liftCoreM <| realizeGlobalConstNoOverload stx[4])
  let gme := stx[5].isNatLit?.get!
  let cellsC := mkConst (← liftCoreM <| realizeGlobalConstNoOverload stx[6])
  let b ← IO.FS.readBinFile stx[2].isStrLit?.get!
  let mut p := 0
  let (magic, p1) := leb b p; p := p1
  if magic != 0x53464231 then throwError "bad magic"
  let (_m, p1) := leb b p; p := p1
  let (_cb, p1) := leb b p; p := p1
  let (nc, p1) := leb b p; p := p1
  if nc != 0 then throwError "group file must not contain cells"
  let natTy := mkConst ``Nat
  let (ns, q) := leb b p; p := q
  let (lo, q) := leb b p; p := q
  let lnty := mkApp (mkConst ``List [0]) natTy
  let mut dsE : Array Expr := #[]
  for k in [0:ns] do
    let (wb, q) := leb b p; p := q
    let (nt, q) := leb b p; p := q
    let mut xs : Array Expr := #[]
    for _ in [0:nt] do
      xs := xs.push (natE (natOfBytes b p wb)); p := p + wb
    let dn := pfx.str s!"d{k}"
    addList dn natTy xs
    dsE := dsE.push (mkConst dn)
  addDef (pfx.str "ds") (mkApp (mkConst ``List [0]) lnty) (listE 0 lnty dsE)
  let dsC := mkConst (pfx.str "ds")
  let lhs := mkApp6 (mkConst ``Delta5.K5.StFast.allB) S G (natE gme) cellsC (natE lo) dsC
  let boolT := mkConst ``Bool
  liftCoreM <| addDecl <| Declaration.thmDecl
    { name := pfx.str "ok", levelParams := [], type := mkApp3 (mkConst ``Eq [1]) boolT lhs (mkConst ``Bool.true),
      value := mkApp2 (mkConst ``Eq.refl [1]) boolT (mkConst ``Bool.true) }
  liftCoreM <| addDecl <| Declaration.thmDecl
    { name := pfx.str "len", levelParams := [],
      type := mkApp3 (mkConst ``Eq [1]) natTy (mkApp2 (mkConst ``List.length [0]) lnty dsC) (natE ns),
      value := mkApp2 (mkConst ``Eq.refl [1]) natTy (natE ns) }

end Delta5.K5.StFast.Load
