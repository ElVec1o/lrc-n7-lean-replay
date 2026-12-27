import Mathlib
import LRSpectrumFull.Delta5.N7.WLeafQ2O

/-!
# N7.WLeafQ2P: `runChunkQ2_sound` (LEAN_WLEAFQ2, 2026-12-26)

A chunk that checks gives, for the start cell `rowsOf p T0 n0` (decoded rows of the packed start table), the covering statement
`SemQ`: every point of the box inside the cell lies in the region of a leaf witness (facets `Wit.fs` of a witness read by `readWit`),
or on a degenerate hyperplane, or in the cell of a hole.
-/

namespace Delta5.N7acc.Q
open Delta5.N7acc

theorem runChunkQ2_sound (H : Hdr) (p : Par) (hp : PF p) (rd : List ℕ → Option (ℕ × ℕ × List ℕ)) (hrd : RdSound H p rd)
    (fuel : ℕ) (toks : List ℕ) (T0 n0 : ℕ) (h : runChunkQ2 rd p fuel toks T0 n0 = true) :
    ∃ os : List OQ, (∀ x, Box x → Cell (p.L - 1) (rowsOf p T0 n0) x → ∃ o ∈ os, OQholds p o x) ∧ (∀ o ∈ os, OQok H o) := by
  unfold runChunkQ2 at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨htab, hw⟩ := h
  cases hwk : walkQ2 rd p fuel toks T0 with
  | none => rw [hwk] at hw; simp at hw
  | some ts' =>
    rw [hwk] at hw
    cases ts' with
    | cons a b => simp at hw
    | nil =>
      obtain ⟨os, hs, hok⟩ := (walk_loop_sound2 H p hp rd hrd fuel).1 toks T0 [] (tableOK_valid p hp T0 n0 htab) hwk
      refine ⟨os, ?_, hok⟩
      intro x hx hc
      exact hs x hx ((cellT_iff_rows p hp T0 n0 htab x).2 hc)

end Delta5.N7acc.Q

#print axioms Delta5.N7acc.Q.runChunkQ2_sound
