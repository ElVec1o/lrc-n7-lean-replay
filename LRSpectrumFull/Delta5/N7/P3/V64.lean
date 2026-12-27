import LRSpectrumFull.Delta5.K6.Fast3.PQTable

/-!
# Delta5.N7.P3.V64: the V leaf with 64-bit pool lanes (leaf tag 15), TILE_FIX 2026-12-27

The V leaf of `Fast3/NV.lean` reads 32-bit lanes; tile windows reach 33 to 39 bits (about 46 at z2 = 320), so the
converter used to refuse them ("Vbig").  This file is the same reader with 64-bit lanes: `ln64`, `winsFrom64`, `pairsFrom64`
are copies of `ln`, `winsFrom`, `pairsFrom` with width 64, and `vRead64` is `vCheckL` on the lists they produce.
`vCheckL_sound` holds for ARBITRARY lists, so `vRead64_sound` is the same one-line proof as `vRead_sound`; the reader and
the pool stay untrusted.  `leaves7` = `leaves6` plus this leaf at index 13 (tag 15); `chunkChk7` / `chunk7_sound` prove the
same statement `PSem6 tbl root` as `chunk6_sound` (so a chunk checked with `chunkChk6` also passes `chunkChk7`).
-/

open CoveringAtInfinity Delta5.Plan.All Delta5.K6 Delta5.K6.Fast Delta5.K6.Fast2

namespace Delta5.K6.Fast3

def ln64 (T i : ℕ) : ℕ := Nat.land (Nat.shiftRight T (Nat.mul 64 i)) 18446744073709551615

def winsFrom64 (T : ℕ) : ℕ → ℕ → List (ℕ × ℕ × ℕ × ℕ)
  | _, 0 => []
  | i, f + 1 => (ln64 T (4 * i + 1), ln64 T (4 * i + 2), ln64 T (4 * i + 3), ln64 T (4 * i + 4)) :: winsFrom64 T (i + 1) f

def pairsFrom64 (T o : ℕ) : ℕ → ℕ → List (ℕ × ℕ)
  | _, 0 => []
  | i, m + 1 => (ln64 T (o + 2 * i), ln64 T (o + 2 * i + 1)) :: pairsFrom64 T o (i + 1) m

/-- lanes (64 bits): `k`, windows (4 each), `nv`, pairs `(window, lap)`, `tj`, `tN`, `cm`, chain pairs `(index, lap)`. -/
def vRead64 (bs : List (ℕ × ℕ)) (b : NBase) (T : ℕ) : Bool :=
  vCheckL bs b (winsFrom64 T 0 (ln64 T 0)) (pairsFrom64 T (4 * ln64 T 0 + 2) 0 (ln64 T (4 * ln64 T 0 + 1)))
    (ln64 T (4 * ln64 T 0 + 2 * ln64 T (4 * ln64 T 0 + 1) + 2)) (ln64 T (4 * ln64 T 0 + 2 * ln64 T (4 * ln64 T 0 + 1) + 3))
    (pairsFrom64 T (4 * ln64 T 0 + 2 * ln64 T (4 * ln64 T 0 + 1) + 5) 0 (ln64 T (4 * ln64 T 0 + 2 * ln64 T (4 * ln64 T 0 + 1) + 4)))

theorem vRead64_sound (bs : List (ℕ × ℕ)) (b : NBase) (T : ℕ) (h : vRead64 bs b T = true) :
    NodeSem (bs.map bq) (toBase b) :=
  vCheckL_sound _ _ _ _ _ _ _ h

def vI64 (P : ℕ) : NSt → ℕ → Bool
  | .node bs b, pl => vRead64 bs b (poolGet P pl)
  | _, _ => false

def vLeafV64 (P : ℕ) : Leaf nFrame where
  check := vI64 P
  sound := by
    intro s pl h
    cases s with
    | node bs b => exact vRead64_sound bs b _ h
    | gch _ _ _ _ => simp [vI64] at h

/-- tags 2 .. 14 as in `leaves6`, 15 = V with 64-bit lanes -/
def leaves7 (tbl : List (List Ent)) (P : ℕ) : List (Leaf (nFrameH tbl)) :=
  leaves6 tbl P ++ [convH tbl (conv (vLeafV64 P))]

def chunkChk7 (tbl : List (List Ent)) (c : ChP) : Bool :=
  match walk (nFrameH tbl) (leaves7 tbl c.pool) (c.holes.map decSt) nextP (fuelOf c.toks) (decSt c.root) c.toks with
  | some r => r == 1
  | none => false

theorem chunkChk7_sound (tbl : List (List Ent)) (c : ChP) (h : chunkChk7 tbl c = true)
    (hH : ∀ x ∈ c.holes, PSem6 tbl x) : PSem6 tbl c.root := by
  unfold chunkChk7 at h
  split at h
  · rename_i r hr
    refine walk_sound (nFrameH tbl) (leaves7 tbl c.pool) (c.holes.map decSt) nextP ?_ _ _ _ _ hr
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    exact hH y hy
  · exact absurd h (by simp)

/-- **the chunk theorem with P, Q and 64-bit V**: same statement as `chunk6_sound` -/
theorem chunk7_sound (tbl : List (List Ent)) (c : ChP) (h : chunkChk7 tbl c = true) (hH : HSem6 tbl c.holes) :
    PSem6 tbl c.root :=
  chunkChk7_sound tbl c h hH.all

end Delta5.K6.Fast3

#print axioms Delta5.K6.Fast3.vRead64_sound
#print axioms Delta5.K6.Fast3.vLeafV64
#print axioms Delta5.K6.Fast3.chunk7_sound
