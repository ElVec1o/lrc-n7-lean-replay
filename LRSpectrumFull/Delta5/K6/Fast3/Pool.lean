import LRSpectrumFull.Delta5.K6.Fast3.L3

/-!
# Delta5.K6.Fast3.Pool: M and N payloads in a per-chunk POOL (LEAN_K6LEAF, 2026-12-26)

MEASURED (LEAN_K6LEAF/REPORT.md): the cost of reading the token stream is proportional to the number of bits in the
stream (about 12 microseconds per bit, chunk after chunk), and 70 percent of those bits were the M/N payloads.
Here a chunk carries ONE extra numeral, the pool `P`: the M/N payloads are 32-bit lane streams (sentinel 1 on top)
stored side by side in `P`, and the token payload of an M/N leaf is just `len * 2^24 + off` (the slice
`P >>> off`, `len` bits).  Token reading no longer shifts the payloads.

The pool is untrusted: `leavesP P` is a leaf list for EVERY `P`, so `chunkP_sound` needs no property of `P`.
Leaf tags 2 to 7 are the integer leaves of `Fast.NC` (inline payloads, still available as a fallback when a lane
value does not fit 32 bits), tag 8 is `mLeafQ P`, tag 9 is `nLeafQ P`.
-/

open CoveringAtInfinity Delta5.Plan.All Delta5.K6 Delta5.K6.Fast Delta5.K6.Fast2

namespace Delta5.K6.Fast3

/-- lanes of 32 bits, sentinel `1` on top -/
def decQ : ℕ → ℕ → List ℕ
  | 0, _ => []
  | f + 1, x =>
    match Nat.ble x 1 with
    | true => []
    | false => Nat.land x 4294967295 :: decQ f (Nat.shiftRight x 32)

/-- the slice of the pool named by a token payload `len * 2^24 + off` -/
def poolGet (P pl : ℕ) : ℕ :=
  Nat.land (Nat.shiftRight P (Nat.land pl 16777215)) (Nat.sub (Nat.shiftLeft 1 (Nat.shiftRight pl 24)) 1)

def mQ (P : ℕ) : NSt → ℕ → Bool
  | .node bs b, pl => Nat.beq bs.length 6 && swLeafD bs b (decQ 4096 (poolGet P pl))
  | _, _ => false

def nQ (P : ℕ) : NSt → ℕ → Bool
  | .node bs b, pl => (Nat.beq bs.length 4 || Nat.beq bs.length 5) && swLeafD bs b (decQ 4096 (poolGet P pl))
  | _, _ => false

def mLeafQ (P : ℕ) : Leaf nFrame where
  check := mQ P
  sound := by
    intro s pl h
    cases s with
    | node bs b =>
      simp only [mQ, Bool.and_eq_true] at h
      exact swLeafD_sound bs b _ h.2
    | gch _ _ _ _ => simp [mQ] at h

def nLeafQ (P : ℕ) : Leaf nFrame where
  check := nQ P
  sound := by
    intro s pl h
    cases s with
    | node bs b =>
      simp only [nQ, Bool.and_eq_true] at h
      exact swLeafD_sound bs b _ h.2
    | gch _ _ _ _ => simp [nQ] at h

/-- leaf kinds, tags `2 … 9` -/
def leavesP (P : ℕ) : List (Leaf nFrame) := [mLeafN, nLeafN, bLeafN, tLeafN, eLeafN, fLeafN, mLeafQ P, nLeafQ P]

structure ChP where
  root : ℕ
  holes : List ℕ
  toks : ℕ
  pool : ℕ

def chunkChkP (c : ChP) : Bool :=
  match walk nFrame (leavesP c.pool) (c.holes.map decSt) nextP (fuelOf c.toks) (decSt c.root) c.toks with
  | some r => r == 1
  | none => false

theorem chunkChkP_sound (c : ChP) (h : chunkChkP c = true) (hH : ∀ x ∈ c.holes, PSem x) : PSem c.root := by
  unfold chunkChkP at h
  split at h
  · rename_i r hr
    refine walk_sound nFrame (leavesP c.pool) (c.holes.map decSt) nextP ?_ _ _ _ _ hr
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    exact hH y hy
  · exact absurd h (by simp)

/-- **the chunk theorem for pooled chunks**: a passing chunk proves its root from its holes -/
theorem chunkP_sound (c : ChP) (h : chunkChkP c = true) (hH : HSem c.holes) : PSem c.root :=
  chunkChkP_sound c h hH.all

end Delta5.K6.Fast3
