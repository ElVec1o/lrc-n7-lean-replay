import Lean

/-!
# N7.M1.RH.TokDef: define a token list without the term elaborator (RH_DICT, 2026-12-27, from OPUS_READER E5b)

`tokdef toks0 "6 0x990b... 6 0x11d8... 1 0 3 ..."` builds the closed term `List.cons (lit v) (...)` directly and adds it with
`addDecl`, so the KERNEL still type-checks the definition (no new axiom, no trust change: a wrong term only makes the chunk
theorem fail).  Lives in its own module so the command runs compiled.
-/

open Lean Elab Command

namespace RHTok

syntax (name := tokdefCmd) "tokdef " ident str : command

@[command_elab tokdefCmd] def elabTokdef : CommandElab := fun stx => do
  let id := stx[1].getId
  let some s := stx[2].isStrLit? | throwError "tokdef: string literal expected"
  let mut toks : Array Nat := #[]
  for t in s.splitOn " " do
    if !t.isEmpty then
      match Syntax.decodeNatLitVal? t with
      | some v => toks := toks.push v
      | none => throwError "tokdef: bad token {t}"
  let nat := mkConst ``Nat
  let mut e := mkApp (mkConst ``List.nil [Level.zero]) nat
  for i in [0:toks.size] do
    let v := toks[toks.size - 1 - i]!
    e := mkApp3 (mkConst ``List.cons [Level.zero]) nat (mkRawNatLit v) e
  let name := (← getCurrNamespace) ++ id
  liftCoreM <| addDecl <| Declaration.defnDecl {
    name := name, levelParams := [], type := mkApp (mkConst ``List [Level.zero]) nat, value := e,
    hints := ReducibilityHints.abbrev, safety := DefinitionSafety.safe }

end RHTok
