import LRSpectrumFull.Delta5.K5.PFTable
import LRSpectrumFull.Delta5.K5.PFSound4
import LRSpectrumFull.Delta5.N7K4.Fast

/-!
# K5.Data.PFSkel: chunked phase-frame certificates (LEAN_PF32_CHUNK, 2026-12-26)

* `Item = (node, packed tokens)`: a subtree certificate starting at a literal node; packed in blocks of 64 tokens
  (each block one small natural number), so no single huge number is ever decoded.
* `itemsChk tbl xs items`: every item passes `pfChk` (one `decide +kernel` per group of items, one module per group).
* `skGo`/`skChk`: the skeleton walker (splits, U-splits, and `6 i` = "node equals chunk node `lems[i]`").
* `skChk_sound`: if the chunk nodes are `NodeSem` and the skeleton is accepted on a well-formed root, the root is `NodeSem`.
-/

open CoveringAtInfinity

namespace Delta5.Plan.K5

open Delta5.N7K4 (Hit)

abbrev Item := Node × List (Nat × Nat)

def unpack (c : List (Nat × Nat)) : List Nat := c.flatMap fun p => Delta5.N7K4.Fast.decode p.1 p.2

def itemsChk (tbl : List (List Entry)) (xs : List XBox) (l : List Item) : Bool :=
  l.all fun it => pfChk tbl xs it.1 (unpack it.2)

theorem itemsChk_sound (tbl : List (List Entry)) (xs : List XBox) (ht : ∀ l ∈ tbl, StD 9 4 l)
    (hx : ∀ x ∈ xs, WfX x ∧ XBoxSem x) (l : List Item) (hw : ∀ it ∈ l, WfNode it.1)
    (h : itemsChk tbl xs l = true) : ∀ it ∈ l, NodeSem it.1 := by
  intro it hit
  exact pfChk_sound tbl xs ht hx it.1 _ (hw it hit) (List.all_eq_true.1 h it hit)

deriving instance DecidableEq for Node

def skGo (lems : List Node) : ℕ → Node → List ℕ → Option (List ℕ)
  | 0, _, _ => none
  | n + 1, b, toks =>
    match toks with
    | 0 :: a :: r =>
      match splitN b a with
      | some (L, R) => match skGo lems n L r with
                       | some r2 => skGo lems n R r2
                       | none => none
      | none => none
    | 1 :: r =>
      match b.c1 with
      | none => match skGo lems n { b with c1 := some (qdbl b.c0) } r with
                | some r2 => skGo lems n { b with c0 := qdbl b.c0 } r2
                | none => none
      | some _ => none
    | 6 :: i :: r =>
      match getI lems i with
      | some b' => cond (decide (b' = b)) (some r) none
      | none => none
    | _ => none

def skChk (lems : List Node) (b : Node) (toks : List ℕ) : Bool :=
  match skGo lems 64 b toks with
  | some [] => true
  | _ => false

theorem skGo_sound (lems : List Node) (hl : ∀ b ∈ lems, NodeSem b) :
    ∀ (n : ℕ) (b : Node) (toks r : List ℕ), WfNode b → skGo lems n b toks = some r → NodeSem b := by
  intro n
  induction n with
  | zero => intro b toks r _ h; simp [skGo] at h
  | succ n ih =>
    intro b toks r hb h
    rcases toks with _ | ⟨t, toks⟩
    · simp [skGo] at h
    rcases t with _ | _ | _ | _ | _ | _ | _ | t
    · rcases toks with _ | ⟨a, toks⟩
      · simp [skGo] at h
      simp only [skGo] at h
      cases hs : splitN b a with
      | none => simp [hs] at h
      | some LR =>
        obtain ⟨L, R⟩ := LR
        simp only [hs] at h
        cases hl' : skGo lems n L toks with
        | none => simp [hl'] at h
        | some r2 =>
          simp only [hl'] at h
          obtain ⟨wL, wR, hsem⟩ := splitN_sound b a L R hb hs
          exact hsem (ih L toks r2 wL hl') (ih R r2 r wR h)
    · simp only [skGo] at h
      cases hc1 : b.c1 with
      | some c => simp [hc1] at h
      | none =>
        simp only [hc1] at h
        cases hl' : skGo lems n { b with c1 := some (qdbl b.c0) } toks with
        | none => simp [hl'] at h
        | some r2 =>
          simp only [hl'] at h
          obtain ⟨wL, wR, hsem⟩ := usplit_sound b hb hc1
          exact hsem (ih _ toks r2 wL hl') (ih _ r2 r wR (by simpa [hc1] using h))
    · simp [skGo] at h
    · simp [skGo] at h
    · simp [skGo] at h
    · simp [skGo] at h
    · rcases toks with _ | ⟨i, toks⟩
      · simp [skGo] at h
      simp only [skGo] at h
      cases hg : getI lems i with
      | none => simp [hg] at h
      | some b' =>
        simp only [hg] at h
        by_cases hq : b' = b
        · subst hq; exact hl _ (getI_mem hg)
        · simp [hq] at h
    · simp [skGo] at h

theorem skChk_sound (lems : List Node) (hl : ∀ b ∈ lems, NodeSem b) (b : Node) (toks : List ℕ) (hb : WfNode b)
    (h : skChk lems b toks = true) : NodeSem b := by
  unfold skChk at h
  cases hg : skGo lems 64 b toks with
  | none => simp [hg] at h
  | some r => exact skGo_sound lems hl 64 b toks r hb hg

/-! ## the table: each list is a shift/reflection of a pinned pattern, with the pin index stored -/

def witChk (pins : List (List Entry)) : List (List Entry) → List ℕ → Bool
  | [], [] => true
  | l :: t, i :: w => (match getI pins i with | some l0 => derivedB l0 l | none => false) && witChk pins t w
  | _, _ => false

theorem tbl_sound_w (pins : List (List Entry)) (hp : ∀ l ∈ pins, StD 9 4 l) :
    ∀ (tbl : List (List Entry)) (wit : List ℕ), witChk pins tbl wit = true → ∀ l ∈ tbl, StD 9 4 l := by
  intro tbl
  induction tbl with
  | nil => intro wit _ l hl; simp at hl
  | cons a t ih =>
    intro wit h l hl
    rcases wit with _ | ⟨i, w⟩
    · simp [witChk] at h
    simp only [witChk, Bool.and_eq_true] at h
    rcases List.mem_cons.1 hl with rfl | hl
    · cases hg : getI pins i with
      | none => simp [hg] at h
      | some l0 =>
        simp only [hg] at h
        exact derivedB_sound (hp l0 (getI_mem hg)) h.1
    · exact ih w h.2 l hl

end Delta5.Plan.K5

#print axioms Delta5.Plan.K5.tbl_sound_w
#print axioms Delta5.Plan.K5.skChk_sound
#print axioms Delta5.Plan.K5.itemsChk_sound
