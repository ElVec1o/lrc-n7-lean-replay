import LRSpectrumFull.Delta5.Plan.K5.Statements

/-!
# Plan.K5.PF: Theorem PF in Lean, the cell/ray/E/X tree checker for `z_3 ≥ 32` (design skeleton)

Stand-alone, no `sorry`.  The checker `pfChk` below is EXECUTABLE (core `Nat`/`Int` only, kernel GMP path); its
soundness and the three hand lemmas are `Prop`s marked TODO with a line estimate.

Certificate (`K5_PHASE/cert/pf_c32.cert`, re-encoded by a converter): pre-order token list of `Nat`s
* `0 a`             split axis `a ∈ {0,1,2}` (z_1, z_2, z_3) at the midpoint; LEFT child gets `≤ mid`, RIGHT child `> mid`
* `1`               U-split of an unbounded node `[C0, ∞)` into `[C0, 2C0]` and `(2C0, ∞)`
* `2 li r s`        cell leaf (Lemma C): table pattern `li`, reflected iff `r = 1`, shift `s` (zig-zag `Int`); laps
                    `M_j = j s + κ'_j ≥ 0`
* `3 li r tn td`    ray leaf (Lemma Ry): pattern `li` (reflected iff `r = 1`), `T0 = tn / td`, `ρ0 = 1 / C0`
* `4`               E leaf: `h_2 < l_1`, or `h_2 = l_1` with a STRICT lower bound on `z_1` (no closure argument needed)
* `5 bi`            X leaf: the node box lies inside box `bi` of the zg box list (closed by a packed box theorem)

Design points (see PLAN.md §3):
* strict/non-strict routing replaces Theorem T's closure argument for E leaves (~20 lines instead of ~150);
* the table holds one representative per class; reflection is a leaf bit, shift is the leaf's `s` (Lemmas S, R
  proved once, `St_shift`, `St_refl`);
* one parametric Lemma C / Lemma Ry, no per-cell proof terms; the 35,232 + 73 + 110 + 1,949 leaves are one
  `decide +kernel` per chunk.
-/

open CoveringAtInfinity

namespace Delta5.Plan.K5

open Delta5.N7K4 (Hit)

/-! ## 1. the list statement at level `1/D` (generic `D`; `RiffordN6.St` is `D = 8`) -/

abbrev Entry := ℕ × ℤ

/-- `St(m+1; l)` at level `1/D`: `m` runners besides the base (speed 1), all phases. -/
def StD (D m : ℕ) (l : List Entry) : Prop :=
  ∀ w : Fin m → ℝ, (∀ i, 1 ≤ w i) → ∀ X : Fin m → ℝ,
    ∃ e ∈ l, ∃ τ : ℝ, (e.2 : ℝ) + 1 / D ≤ τ ∧ τ ≤ (e.2 : ℝ) + 1 - 1 / D ∧
      ∀ i, 1 / (D : ℝ) ≤ nd ((e.1 : ℝ) * X i + τ * w i)

/-- TODO (Lemma S, ~25 lines): substitute `X ↦ X - c w`. -/
def StShiftStmt : Prop :=
  ∀ (D m : ℕ) (l : List Entry) (c : ℤ), StD D m l → StD D m (l.map fun e => (e.1, e.2 + (e.1 : ℤ) * c))

/-- TODO (Lemma R, ~25 lines): `X ↦ -X`, `τ ↦ -τ`, `nd` is even. -/
def StReflStmt : Prop :=
  ∀ (D m : ℕ) (l : List Entry), StD D m l → StD D m (l.map fun e => (e.1, -e.2 - 1))

/-! ## 2. the executable checker -/

abbrev Q := ℕ × ℕ          -- `(n, d)`, value `n / d`, `d > 0`

def qred (a : Q) : Q := (a.1 / Nat.gcd a.1 a.2, a.2 / Nat.gcd a.1 a.2)
def qle (a b : Q) : Bool := Nat.ble (a.1 * b.2) (b.1 * a.2)
def qlt (a b : Q) : Bool := Nat.blt (a.1 * b.2) (b.1 * a.2)
def qmid (a b : Q) : Q := qred (a.1 * b.2 + b.1 * a.2, 2 * a.2 * b.2)
def qdbl (a : Q) : Q := qred (2 * a.1, a.2)

/-- a node: `z_1 ∈ [l1, h1]` (`(l1, h1]` if `s1`), `z_2 ∈ [l2, h2]`, `z_3 ∈ [c0, c1]` (`c1 = none`: unbounded).
Only the strictness of `l1` is tracked (it is the only one a leaf test uses). -/
structure Node where
  l1 : Q
  h1 : Q
  l2 : Q
  h2 : Q
  c0 : Q
  c1 : Option Q
  s1 : Bool

/-- Lemma G, `(G1) ∧ (G2)` for both slow speeds, in integers (`D = 9`). -/
def g1 (u v : Q) (r : ℕ) : Bool := Nat.ble ((9 * r + 1) * u.2) (9 * u.1) && Nat.ble (9 * v.1) ((9 * r + 8) * v.2)

def g2 (u v l h : Q) : Bool :=
  Nat.ble (u.2 * l.2) (9 * u.1 * l.1) &&
    Nat.ble (9 * v.1 * h.1) ((9 * ((9 * u.1 * l.1 - u.2 * l.2) / (9 * (u.2 * l.2))) + 8) * v.2 * h.2)

def gOK (b : Node) (u v : Q) : Bool :=
  Nat.blt 0 u.2 && Nat.blt 0 v.2 && (g1 u v 0 || g1 u v 1) && g2 u v b.l1 b.h1 && g2 u v b.l2 b.h2

def kap (r : Bool) (κ : ℤ) : ℤ := cond r (-κ - 1) κ

def zz (z : ℕ) : ℤ := cond (Nat.beq (z % 2) 0) (Int.ofNat (z / 2)) (Int.negSucc (z / 2))

/-- Lemma C test for one entry: `[(M + 1/9)/c1, (M + 8/9)/c0] ⊆ Γ(Y)` with `M = j s + κ' ≥ 0` -/
def cellE (b : Node) (c1 : Q) (r : Bool) (s : ℤ) (e : Entry) : Bool :=
  decide (0 ≤ (e.1 : ℤ) * s + kap r e.2) &&
    gOK b ((9 * ((e.1 : ℤ) * s + kap r e.2).toNat + 1) * c1.2, 9 * c1.1)
          ((9 * ((e.1 : ℤ) * s + kap r e.2).toNat + 8) * b.c0.2, 9 * b.c0.1)

/-- Lemma Ry test for one entry: `[j T0 - a ρ0, j (T0 + ρ0) + b ρ0] ⊆ Γ(Y)`, `ρ0 = 1 / C0` -/
def rayE (b : Node) (r : Bool) (tn td : ℕ) (e : Entry) : Bool :=
  gOK b ((9 * (e.1 : ℤ) * tn * b.c0.1 - (-(9 * kap r e.2 + 1)).toNat * td * b.c0.2).toNat, 9 * td * b.c0.1)
        (9 * e.1 * (tn * b.c0.1 + b.c0.2 * td) + (9 * kap r e.2 + 8).toNat * td * b.c0.2, 9 * td * b.c0.1)

/-- X leaf: node box inside a closed zg box `(l1, h1, l2, h2, c0, c1)` -/
abbrev XBox := Q × Q × Q × Q × Q × Q

def inBox (b : Node) (x : XBox) : Bool :=
  match b.c1 with
  | none => false
  | some c1 => qle x.1 b.l1 && qle b.h1 x.2.1 && qle x.2.2.1 b.l2 && qle b.h2 x.2.2.2.1 &&
      qle x.2.2.2.2.1 b.c0 && qle c1 x.2.2.2.2.2

def getI {α : Type} : List α → ℕ → Option α
  | [], _ => none
  | a :: _, 0 => some a
  | _ :: l, n + 1 => getI l n

def splitN (b : Node) : ℕ → Option (Node × Node)
  | 0 => some ({ b with h1 := qmid b.l1 b.h1 }, { b with l1 := qmid b.l1 b.h1, s1 := true })
  | 1 => some ({ b with h2 := qmid b.l2 b.h2 }, { b with l2 := qmid b.l2 b.h2 })
  | 2 => match b.c1 with
         | some c1 => some ({ b with c1 := some (qmid b.c0 c1) }, { b with c0 := qmid b.c0 c1 })
         | none => none
  | _ => none

def pfGo (tbl : List (List Entry)) (xs : List XBox) : ℕ → Node → List ℕ → Option (List ℕ)
  | 0, _, _ => none
  | n + 1, b, toks =>
    match toks with
    | 0 :: a :: r =>
      match splitN b a with
      | some (L, R) => match pfGo tbl xs n L r with
                       | some r2 => pfGo tbl xs n R r2
                       | none => none
      | none => none
    | 1 :: r =>
      match b.c1 with
      | none => match pfGo tbl xs n { b with c1 := some (qdbl b.c0) } r with
                | some r2 => pfGo tbl xs n { b with c0 := qdbl b.c0 } r2
                | none => none
      | some _ => none
    | 2 :: li :: rb :: s :: r =>
      match b.c1, getI tbl li with
      | some c1, some l => cond (l.all (cellE b c1 (Nat.beq rb 1) (zz s))) (some r) none
      | _, _ => none
    | 3 :: li :: rb :: tn :: td :: r =>
      match b.c1, getI tbl li with
      | none, some l => cond (Nat.blt 0 td && l.all (rayE b (Nat.beq rb 1) tn td)) (some r) none
      | _, _ => none
    | 4 :: r => cond (qlt b.h2 b.l1 || (b.s1 && qle b.h2 b.l1)) (some r) none
    | 5 :: bi :: r =>
      match getI xs bi with
      | some x => cond (inBox b x) (some r) none
      | none => none
    | _ => none

/-- the root of `pf_c32.cert`: `z_1, z_2 ∈ [1, 8]`, `z_3 ≥ 32` -/
def root32 : Node := ⟨(1, 1), (8, 1), (1, 1), (8, 1), (32, 1), none, false⟩

def pfChk (tbl : List (List Entry)) (xs : List XBox) (b : Node) (toks : List ℕ) : Bool :=
  match pfGo tbl xs 64 b toks with
  | some [] => true
  | _ => false

/-! ## 3. semantics and the TODO soundness statements -/

noncomputable def qv (a : Q) : ℝ := (a.1 : ℝ) / a.2

/-- a sorted K = 5 configuration in the node -/
def InNode (b : Node) (u : ℕ → ℝ) : Prop :=
  u 0 = 1 ∧ 1 ≤ u 1 ∧ u 1 ≤ u 2 ∧ u 2 ≤ u 3 ∧ u 3 ≤ u 4 ∧ u 4 ≤ u 5 ∧ u 5 ≤ u 6 ∧ u 6 ≤ u 7 ∧
    (if b.s1 then qv b.l1 < u 1 else qv b.l1 ≤ u 1) ∧ u 1 ≤ qv b.h1 ∧ qv b.l2 ≤ u 2 ∧ u 2 ≤ qv b.h2 ∧
    qv b.c0 ≤ u 3 ∧ (∀ c1, b.c1 = some c1 → u 3 ≤ qv c1)

def NodeSem (b : Node) : Prop := ∀ u, InNode b u → Hit 9 u

def XBoxSem (x : XBox) : Prop :=
  ∀ u : ℕ → ℝ, u 0 = 1 → 1 ≤ u 1 → u 1 ≤ u 2 → u 2 ≤ u 3 → u 3 ≤ u 4 → u 4 ≤ u 5 → u 5 ≤ u 6 → u 6 ≤ u 7 →
    qv x.1 ≤ u 1 → u 1 ≤ qv x.2.1 → qv x.2.2.1 ≤ u 2 → u 2 ≤ qv x.2.2.2.1 →
    qv x.2.2.2.2.1 ≤ u 3 → u 3 ≤ qv x.2.2.2.2.2 → Hit 9 u

/-- TODO (Lemma G, ~60 lines): what `gOK` says about real times. -/
def LemmaGStmt : Prop :=
  ∀ (b : Node) (u v : Q), gOK b u v = true → ∀ t : ℝ, qv u ≤ t → t ≤ qv v →
    t ∈ KRounds 2 (1 / (9 : ℝ)) ∧ ∀ y : ℝ, ((qv b.l1 ≤ y ∧ y ≤ qv b.h1) ∨ (qv b.l2 ≤ y ∧ y ≤ qv b.h2)) →
      t * y ∈ K (1 / (9 : ℝ))

/-- TODO (Lemma C, ~120 lines; uses `StD 9 4`, `StShiftStmt`, `StReflStmt`, Lemma G). -/
def LemmaCStmt : Prop :=
  ∀ (b : Node) (c1 : Q) (l : List Entry) (r : Bool) (s : ℤ), StD 9 4 l → b.c1 = some c1 →
    l.all (cellE b c1 r s) = true → NodeSem b

/-- TODO (Lemma Ry, ~120 lines; the integer `N` with `N ρ ∈ [T0, T0 + ρ0]`, then the Lemma C argument). -/
def LemmaRyStmt : Prop :=
  ∀ (b : Node) (l : List Entry) (r : Bool) (tn td : ℕ), StD 9 4 l → b.c1 = none → 0 < td →
    l.all (rayE b r tn td) = true → NodeSem b

/-- TODO (walker soundness, ~200 lines: split covering with the strict/non-strict routing, U-split, E leaf by
`u 1 ≤ u 2`, X leaf by `inBox`).  Mirrors `Packed.goS_sound`. -/
def PFSoundStmt : Prop :=
  ∀ (tbl : List (List Entry)) (xs : List XBox) (b : Node) (toks : List ℕ),
    (∀ l ∈ tbl, StD 9 4 l) → (∀ x ∈ xs, XBoxSem x) → pfChk tbl xs b toks = true → NodeSem b

/-- PROVED: the root node semantics is the unbounded slab. -/
theorem slabInf_of_root (h : NodeSem root32) : K5SlabInf 32 := by
  intro u h0 h1 h12 h23 h34 h45 h56 h67 h2 hlo
  refine h u ⟨h0, h1, h12, h23, h34, h45, h56, h67, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [root32, qv] <;> first | linarith | (push_cast at hlo; linarith)

/-- PROVED composition: `z_3 ≥ 32` from the TODO statements, the table, the boxes and ONE kernel run. -/
theorem slabInf_of_PF (hS : PFSoundStmt) (tbl : List (List Entry)) (xs : List XBox) (toks : List ℕ)
    (ht : ∀ l ∈ tbl, StD 9 4 l) (hx : ∀ x ∈ xs, XBoxSem x) (hc : pfChk tbl xs root32 toks = true) :
    K5SlabInf 32 :=
  slabInf_of_root (hS tbl xs root32 toks ht hx hc)

/-! ## 4. a smoke instance (kernel): a one-leaf certificate and a tamper -/

/-- the leaf `E` is rejected at the root (no strict bound, `h2 = 8 > 1 = l1`) -/
example : pfChk [] [] root32 [4] = false := by decide
/-- an X leaf needs a bounded node: rejected at the root -/
example : pfChk [] [⟨(1, 1), (8, 1), (1, 1), (8, 1), (32, 1), (64, 1)⟩] root32 [5, 0] = false := by decide
/-- U-split, then X on `[32, 64]`, then X on `(64, ∞)` is rejected (unbounded) -/
example : pfChk [] [⟨(1, 1), (8, 1), (1, 1), (8, 1), (32, 1), (64, 1)⟩] root32 [1, 5, 0, 5, 0] = false := by decide

end Delta5.Plan.K5
