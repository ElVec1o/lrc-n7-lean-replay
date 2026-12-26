import LRSpectrumFull.Delta5.K6.Fast.NC

set_option Elab.async false

/-!
# Delta5.K6.Fast2.Pack: one numeral per chunk (LEAN_K6SPLIT, 2026-12-26)

Measured (LEAN_K6SPLIT/REPORT.md): in the LEAN_K6TOK design 75-80 percent of the per-split cost is ELABORATION of
the theorem statements (nested list/tuple/constructor syntax, one statement per chunk and a second one for `sem_`),
plus linters; the kernel walk is about 8 ms of about 36 ms.  Here a chunk is three numerals `(root, holes, toks)`.

* `decSt R` unpacks a state from 128-bit fields of ONE natural number `R` (an UNTRUSTED decoder: every theorem is
  stated about `decSt R`, so a wrong decoder can only make a check fail, never make a false statement true).
* `nextP T` reads tokens off ONE natural number (8 bit tag, 24 bit payload length, payload; sentinel 1 on top).
* `chunkChk` runs the generic walker `walk nFrame nLeaves` of `Delta5.Plan.All` (so soundness is `walk_sound`).
* `chunk_sound`: one theorem per chunk (`chunkChk c = true`, `HSem c.holes`, so `PSem c.root`); the holes are
  discharged by the `PSem` theorems of the child chunks (same file or imported).  (A list-of-chunks checker was
  tried and is NOT used: three chunks in ONE `decide +kernel` took 79 s against 0.7 s for two, see REPORT.)
-/

open CoveringAtInfinity Delta5.Plan.All Delta5.K6 Delta5.K6.Fast

namespace Delta5.K6.Fast2

def fld (R i : ℕ) : ℕ := (R >>> (128 * i)) &&& (2 ^ 128 - 1)

def boxesP (R : ℕ) : ℕ → ℕ → List (ℕ × ℕ)
  | _, 0 => []
  | i, k + 1 => (fld R (5 + 2 * i), fld R (6 + 2 * i)) :: boxesP R (i + 1) k

/-- unpack a state: field 0 kind (0 bd, 1 ub, 2 no, 3 gch), 1 number of boxes, 2-4 base data, then boxes -/
def decSt (R : ℕ) : NSt :=
  match fld R 0 with
  | 0 => .node (boxesP R 0 (fld R 1)) (.bd (fld R 2) (fld R 3))
  | 1 => .node (boxesP R 0 (fld R 1)) (.ub (fld R 2))
  | 2 => .node (boxesP R 0 (fld R 1)) .no
  | _ => .gch (boxesP R 0 (fld R 1)) (fld R 2) (fld R 3) (fld R 4)

/-- next token of the stream `T` (sentinel bit on top); `none` at the end -/
def nextP (T : ℕ) : Option (ℕ × ℕ × ℕ) :=
  if T ≤ 1 then none else
  some (T &&& 255, (T >>> 32) &&& ((1 <<< ((T >>> 8) &&& 16777215)) - 1), T >>> (32 + ((T >>> 8) &&& 16777215)))

structure Ch where
  root : ℕ
  holes : List ℕ
  toks : ℕ

def fuelOf (T : ℕ) : ℕ := Nat.log2 T / 32 + 2

def chunkChk (c : Ch) : Bool :=
  match walk nFrame nLeaves (c.holes.map decSt) nextP (fuelOf c.toks) (decSt c.root) c.toks with
  | some r => r == 1
  | none => false

def PSem (R : ℕ) : Prop := KSem (toK (decSt R))

theorem chunkChk_sound (c : Ch) (h : chunkChk c = true) (hH : ∀ x ∈ c.holes, PSem x) : PSem c.root := by
  unfold chunkChk at h
  split at h
  · rename_i r hr
    refine walk_sound nFrame nLeaves (c.holes.map decSt) nextP ?_ _ _ _ _ hr
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    exact hH y hy
  · exact absurd h (by simp)

/-- all listed holes hold -/
def HSem : List ℕ → Prop
  | [] => True
  | h :: t => PSem h ∧ HSem t

theorem HSem.all : ∀ {l : List ℕ}, HSem l → ∀ x ∈ l, PSem x
  | [], _, x, hx => by simp at hx
  | y :: ys, h, x, hx => by
    rcases List.mem_cons.1 hx with rfl | hx
    · exact h.1
    · exact HSem.all h.2 x hx

/-- **the chunk theorem**: a passing chunk proves its root from its holes -/
theorem chunk_sound (c : Ch) (h : chunkChk c = true) (hH : HSem c.holes) : PSem c.root :=
  chunkChk_sound c h hH.all

end Delta5.K6.Fast2
