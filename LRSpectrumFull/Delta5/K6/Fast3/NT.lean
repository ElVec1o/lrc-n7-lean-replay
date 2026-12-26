import LRSpectrumFull.Delta5.K6.Fast3.L4

/-!
# Delta5.K6.Fast3.NT: the unary node T (LEAN_K6LEAVES2, 2026-12-26)

FABLE_K6 PROOFS sec. 1.  At a node with a bounded base `[p, q]` for `v = z a`, the single child has the boxes of the
node plus the box `(p, q)` (multiplicity 1) and the base `[p, ∞)` for `z (a + 1)`: every point of the node has
`p ≤ z a ≤ q` and `z (a + 1) ≥ z a ≥ p`.  Only monotonicity is used.

The walker splits into TWO children, so the node is the split code `15` with second child the empty state
`node [(1, 0)] no` (one leaf `E` closes it).  `nFrameT` has the same states and meaning as `nFrame`;
`conv` turns every leaf of `nFrame` into a leaf of `nFrameT` (same check, same soundness proof).
-/

open CoveringAtInfinity Delta5.Plan.All Delta5.K6 Delta5.K6.Fast Delta5.K6.Fast2

namespace Delta5.K6.Fast3

/-- the T split: the child with the new box `(p,q)` and base `[p, ∞)`, and the empty state -/
def nTSplit : NSt → Option (NSt × NSt)
  | .node bs (.bd p q) =>
    if bs.length < 7 then some (.node (bs ++ [(p, q)]) (.ub p), .node [(1, 0)] .no) else none
  | _ => none

theorem nTSplit_sound (s l r : NSt) (h : nTSplit s = some (l, r)) (hl : KSem (toK l)) : KSem (toK s) := by
  cases s with
  | gch bs p q k => simp [nTSplit] at h
  | node bs b =>
    cases b with
    | ub _ => simp [nTSplit] at h
    | no => simp [nTSplit] at h
    | bd p q =>
      simp only [nTSplit] at h
      split_ifs at h with h7
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hl' : NodeSem ((bs ++ [(p, q)]).map bq) (.ub (tq p)) := hl
      show NodeSem (bs.map bq) (.bd (tq p) (tq q))
      intro z hz hpos hB hbz
      have hbz' : (tq p : ℝ) ≤ z (bs.map bq).length ∧ z (bs.map bq).length ≤ (tq q : ℝ) := hbz
      apply hl' z hz hpos
      · rw [List.map_append, InB_append]
        refine ⟨hB, ?_⟩
        simp only [List.map_cons, List.map_nil, InB, and_true, bq]
        simpa using hbz'
      · show (tq p : ℝ) ≤ z ((bs ++ [(p, q)]).map bq).length
        refine le_trans hbz'.1 (hz ?_)
        simp

/-- split code of the T node -/
def tCode : ℕ := 15

def nSplitT (s : NSt) (k : ℕ) : Option (NSt × NSt) :=
  if k = 15 then nTSplit s else nSplit s k

/-- the frame with the T split (same states and meaning as `nFrame`) -/
def nFrameT : Frame where
  St := NSt
  deq := inferInstance
  Sem := fun s => KSem (toK s)
  split := nSplitT
  split_sound := by
    intro s p a b h ha hb
    by_cases hp : p = 15
    · simp only [nSplitT, hp, if_true] at h
      exact nTSplit_sound s a b h ha
    · simp only [nSplitT, hp, if_false] at h
      exact nFrame.split_sound s p a b h ha hb

/-- a leaf of `nFrame` is a leaf of `nFrameT` (same check, same proof) -/
def conv (l : Leaf nFrame) : Leaf nFrameT where
  check := l.check
  sound := l.sound

end Delta5.K6.Fast3

#print axioms Delta5.K6.Fast3.nTSplit_sound
#print axioms Delta5.K6.Fast3.nFrameT
