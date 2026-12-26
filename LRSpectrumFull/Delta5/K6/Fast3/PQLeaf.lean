import LRSpectrumFull.Delta5.K6.Fast3.PQ

/-!
# Delta5.K6.Fast3.PQLeaf: leaves 13 (P) and 14 (Q), the conditional frame and the chunk theorem (LEAN_K6PQ, 2026-12-26)

`nFrameH tbl` has the states and splits of `nFrameT` but the meaning `TblOK tbl → KSem (toK s)`: every statement proved
with it is CONDITIONAL on the St(5) table hypothesis `TblOK tbl` (see `PQ.lean`), and the Boolean chunk checks
`chunkChk6 tbl c = true` contain no proof term.  Tags 2 .. 12 are the leaves of `leaves5` (lifted by `convH`),
13 = `pLeafH` (payload lanes `[li, r, sz]`), 14 = `qLeafH` (payload lanes `[li, tn, td]`), both in the pool.
-/

open CoveringAtInfinity Delta5.Plan.All Delta5.K6 Delta5.K6.Fast Delta5.K6.Fast2

namespace Delta5.K6.Fast3

def nFrameH (tbl : List (List Ent)) : Frame where
  St := NSt
  deq := inferInstance
  Sem := fun s => TblOK tbl → KSem (toK s)
  split := nSplitT
  split_sound := by
    intro s p a b h ha hb hT
    exact nFrameT.split_sound s p a b h (ha hT) (hb hT)

def convH (tbl : List (List Ent)) (l : Leaf nFrameT) : Leaf (nFrameH tbl) where
  check := l.check
  sound := fun s p h _ => l.sound s p h

def pRead (tbl : List (List Ent)) (bs : List (ℕ × ℕ)) (b : NBase) (T : ℕ) : Bool :=
  match tbl[ln T 0]? with
  | some l => pCheckL bs b l (Nat.beq (ln T 1) 1) (((ln T 2 : ℕ) : ℤ) - 4096)
  | none => false

def qRead (tbl : List (List Ent)) (bs : List (ℕ × ℕ)) (b : NBase) (T : ℕ) : Bool :=
  match tbl[ln T 0]? with
  | some l => qCheckL bs b l (ln T 1) (ln T 2)
  | none => false

theorem pRead_sound (tbl : List (List Ent)) (hT : TblOK tbl) (bs : List (ℕ × ℕ)) (b : NBase) (T : ℕ)
    (h : pRead tbl bs b T = true) : NodeSem (bs.map bq) (toBase b) := by
  unfold pRead at h
  cases hl : tbl[ln T 0]? with
  | none => rw [hl] at h; simp at h
  | some l =>
    rw [hl] at h
    exact pCheckL_sound bs b l _ _ (hT l (List.mem_of_getElem? hl)) h

theorem qRead_sound (tbl : List (List Ent)) (hT : TblOK tbl) (bs : List (ℕ × ℕ)) (b : NBase) (T : ℕ)
    (h : qRead tbl bs b T = true) : NodeSem (bs.map bq) (toBase b) := by
  unfold qRead at h
  cases hl : tbl[ln T 0]? with
  | none => rw [hl] at h; simp at h
  | some l =>
    rw [hl] at h
    exact qCheckL_sound bs b l _ _ (hT l (List.mem_of_getElem? hl)) h

def pI (tbl : List (List Ent)) (P : ℕ) : NSt → ℕ → Bool
  | .node bs b, pl => pRead tbl bs b (poolGet P pl)
  | _, _ => false

def qI (tbl : List (List Ent)) (P : ℕ) : NSt → ℕ → Bool
  | .node bs b, pl => qRead tbl bs b (poolGet P pl)
  | _, _ => false

def pLeafH (tbl : List (List Ent)) (P : ℕ) : Leaf (nFrameH tbl) where
  check := pI tbl P
  sound := by
    intro s pl h hT
    cases s with
    | node bs b => exact pRead_sound tbl hT bs b _ h
    | gch _ _ _ _ => simp [pI] at h

def qLeafH (tbl : List (List Ent)) (P : ℕ) : Leaf (nFrameH tbl) where
  check := qI tbl P
  sound := by
    intro s pl h hT
    cases s with
    | node bs b => exact qRead_sound tbl hT bs b _ h
    | gch _ _ _ _ => simp [qI] at h

/-- tags 2 .. 12 as in `leaves5`, 13 = P, 14 = Q -/
def leaves6 (tbl : List (List Ent)) (P : ℕ) : List (Leaf (nFrameH tbl)) :=
  (leaves5 P).map (convH tbl) ++ [pLeafH tbl P, qLeafH tbl P]

def chunkChk6 (tbl : List (List Ent)) (c : ChP) : Bool :=
  match walk (nFrameH tbl) (leaves6 tbl c.pool) (c.holes.map decSt) nextP (fuelOf c.toks) (decSt c.root) c.toks with
  | some r => r == 1
  | none => false

/-- conditional state meaning -/
def PSem6 (tbl : List (List Ent)) (R : ℕ) : Prop := TblOK tbl → KSem (toK (decSt R))

def HSem6 (tbl : List (List Ent)) : List ℕ → Prop
  | [] => True
  | h :: t => PSem6 tbl h ∧ HSem6 tbl t

theorem HSem6.all {tbl : List (List Ent)} : ∀ {l : List ℕ}, HSem6 tbl l → ∀ x ∈ l, PSem6 tbl x
  | [], _, x, hx => by simp at hx
  | y :: ys, h, x, hx => by
    rcases List.mem_cons.1 hx with rfl | hx
    · exact h.1
    · exact HSem6.all h.2 x hx

theorem chunkChk6_sound (tbl : List (List Ent)) (c : ChP) (h : chunkChk6 tbl c = true)
    (hH : ∀ x ∈ c.holes, PSem6 tbl x) : PSem6 tbl c.root := by
  unfold chunkChk6 at h
  split at h
  · rename_i r hr
    refine walk_sound (nFrameH tbl) (leaves6 tbl c.pool) (c.holes.map decSt) nextP ?_ _ _ _ _ hr
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    exact hH y hy
  · exact absurd h (by simp)

/-- **the chunk theorem with P and Q**: a passing chunk proves its root from its holes, under `TblOK tbl` -/
theorem chunk6_sound (tbl : List (List Ent)) (c : ChP) (h : chunkChk6 tbl c = true) (hH : HSem6 tbl c.holes) :
    PSem6 tbl c.root :=
  chunkChk6_sound tbl c h hH.all

end Delta5.K6.Fast3

#print axioms Delta5.K6.Fast3.pLeafH
#print axioms Delta5.K6.Fast3.qLeafH
#print axioms Delta5.K6.Fast3.chunk6_sound
