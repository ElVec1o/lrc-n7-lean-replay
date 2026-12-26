import LRSpectrumFull.Delta5.Plan.K5.Checks.CkD9

/-!
# StFast.Dec: in-kernel decoder for the St(5) bundles (LEAN_STLOAD, 2026-12-26)

The untrusted Meta loader `LoadD9` spent its time building one `Expr` per token.  Here a slice is ONE hex
`Nat` literal, `n` fixed-width (`w` bit) little-endian tokens; `decN w code n` decodes it inside the kernel
(`Nat.shiftRight`, `Nat.mod`, GMP-backed).  Nothing is trusted: the soundness theorem is applied to the
list `decN w code n`, whatever it is.

* `decN`      : tokens of a slice;
* `decCells`  : cells (rows of `m` zigzag tokens), same encoding;
* `allB`      : Boolean mirror of `AllOk` (one kernel evaluation per group of slices);
* `allB_sound`, `allOk_append` : glue so that groups can be checked in independent modules.
-/

noncomputable section
namespace Delta5.K5.StFast

open RiffordN6D9.Ck

/-- tokens `n-1-k`.. of `N`: token `i` is the base-`2^w` digit `i` of `code`, read directly from `code`
(index `N - (k+1)` from the literal predecessor, so no chain of nested shifts is built) -/
def decI (w code N : Nat) : Nat → List Nat
  | 0 => []
  | n+1 => Nat.mod (Nat.shiftRight code (Nat.mul w (Nat.sub N (Nat.succ n)))) (Nat.shiftLeft 1 w) :: decI w code N n

/-- `n` tokens of `w` bits each, least significant first. -/
def decN (w code n : Nat) : List Nat := decI w code n n

/-- rows `nr-1-k`.. of a cell with `nr` rows of `m` zigzag tokens each; row `i` is read directly from `code`
(`Nat.shiftRight code (w*m*i)`), again without a chain of nested shifts -/
def decRowsI (m w code nr : Nat) : Nat → List (List Int)
  | 0 => []
  | k+1 => List.map zz (decN w (Nat.shiftRight code (Nat.mul (Nat.mul w m) (Nat.sub nr (Nat.succ k)))) m) :: decRowsI m w code nr k

/-- `r` rows of `m` zigzag integers -/
def decRows (m w : Nat) (r code : Nat) : List (List Int) := decRowsI m w code r r

/-- a cell is `(number of rows, code)` -/
def decCells (m w : Nat) (cc : List (Nat × Nat)) : List (List (List Int)) :=
  List.map (fun p => decRows m w p.1 p.2) cc

/-- benchmark helpers: force every token / every cell entry (not used in any soundness theorem) -/
def sumL : List Nat → Nat
  | [] => 0
  | a :: l => Nat.add a (sumL l)

def sumDs : List (List Nat) → Nat
  | [] => 0
  | d :: ds => Nat.add (sumL d) (sumDs ds)

def sumRow : List Int → Nat
  | [] => 0
  | a :: l => Nat.add (Int.natAbs a) (sumRow l)

def sumCell : List (List Int) → Nat
  | [] => 0
  | r :: c => Nat.add (sumRow r) (sumCell c)

def sumCells : List (List (List Int)) → Nat
  | [] => 0
  | c :: cs => Nat.add (sumCell c) (sumCells cs)

/-- Boolean mirror of `AllOk` -/
def allB (S : Stmt) (G : List (List (List Int))) (gme : Nat) (cells : List (List (List Int))) :
    Nat → List (List Nat) → Bool
  | _, [] => true
  | k, d :: ds => chkSlice S G gme cells k d && allB S G gme cells (k+1) ds

theorem allB_sound (S : Stmt) (G : List (List (List Int))) (gme : Nat) (cells : List (List (List Int))) :
    ∀ (ds : List (List Nat)) (k : Nat), allB S G gme cells k ds = true → AllOk S G gme cells k ds := by
  intro ds
  induction ds with
  | nil => intro k _; exact True.intro
  | cons d ds ih =>
    intro k h
    simp only [allB, Bool.and_eq_true] at h
    exact ⟨h.1, ih (k+1) h.2⟩

/-- joining two checked groups: `allB` over the concatenation -/
theorem allB_join (S : Stmt) (G : List (List (List Int))) (gme : Nat) (cells : List (List (List Int))) :
    ∀ (ds₁ ds₂ : List (List Nat)) (k k₂ n : Nat), allB S G gme cells k ds₁ = true →
      allB S G gme cells k₂ ds₂ = true → ds₁.length = n → k + n = k₂ →
      allB S G gme cells k (ds₁ ++ ds₂) = true := by
  intro ds₁
  induction ds₁ with
  | nil => intro ds₂ k k₂ n _ h2 hn hk; simp at hn; subst hn; simp at hk; subst hk; simpa using h2
  | cons d ds ih =>
    intro ds₂ k k₂ n h1 h2 hn hk
    simp only [allB, Bool.and_eq_true] at h1
    simp only [List.cons_append, allB, Bool.and_eq_true]
    refine ⟨h1.1, ih ds₂ (k+1) k₂ (n-1) h1.2 h2 ?_ ?_⟩
    · simp at hn; omega
    · simp at hn; omega

theorem allOk_append (S : Stmt) (G : List (List (List Int))) (gme : Nat) (cells : List (List (List Int))) :
    ∀ (ds₁ ds₂ : List (List Nat)) (k : Nat), AllOk S G gme cells k ds₁ →
      AllOk S G gme cells (k + ds₁.length) ds₂ → AllOk S G gme cells k (ds₁ ++ ds₂) := by
  intro ds₁
  induction ds₁ with
  | nil => intro ds₂ k _ h; simpa using h
  | cons d ds ih =>
    intro ds₂ k h1 h2
    refine ⟨h1.1, ?_⟩
    have := ih ds₂ (k+1) h1.2 (by simpa [Nat.add_assoc, Nat.add_comm 1] using h2)
    exact this

end Delta5.K5.StFast
end

#print axioms Delta5.K5.StFast.allB_sound
#print axioms Delta5.K5.StFast.allOk_append
#print axioms Delta5.K5.StFast.allB_join
