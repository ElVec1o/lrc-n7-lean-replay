import LRSpectrumFull.Delta5.K6.Fast3.NX
import LRSpectrumFull.Delta5.K6.Fast3.NV

/-!
# Delta5.K6.Fast3.L5: the pooled walker with T, sharp F, C, R, V (LEAN_K6LEAVES2, 2026-12-26)

Frame `nFrameT` (splits `0, 1, 2, k + 3` as in `nFrame`, and code `15` = node T), leaf tags

| tag | leaf | payload |
|---|---|---|
| 2 | M (integer, inline `decList`) | |
| 3 | N (integer, inline) | |
| 4 | B | `[tn, td]` (`decList`) |
| 5 | T-end of a group descent | |
| 6 | E | |
| 7 | F, sharp constants, levels 3..6 (`fLeafNS`) | `[a1, b1, c1, d1]` (`decList`) |
| 8 | M, pooled index lanes (`mLeafI`) | `len * 2^24 + off` into the pool |
| 9 | N, pooled index lanes (`nLeafI`) | same |
| 10 | C | `[mm]` (`decList`) |
| 11 | R | `[tn, td]` (`decList`) |
| 12 | V, pooled lanes (`vLeafV`) | same as tag 8 |

Soundness is `chunk5_sound`; the pool, the token decoder and every payload are untrusted.
-/

open CoveringAtInfinity Delta5.Plan.All Delta5.K6 Delta5.K6.Fast Delta5.K6.Fast2

namespace Delta5.K6.Fast3

def leaves5 (P : ℕ) : List (Leaf nFrameT) :=
  [conv mLeafN, conv nLeafN, conv bLeafN, conv tLeafN, conv eLeafN, conv fLeafNS, conv (mLeafI P),
    conv (nLeafI P), conv cLeafN, conv rLeafN, conv (vLeafV P)]

def chunkChk5 (c : ChP) : Bool :=
  match walk nFrameT (leaves5 c.pool) (c.holes.map decSt) nextP (fuelOf c.toks) (decSt c.root) c.toks with
  | some r => r == 1
  | none => false

theorem chunkChk5_sound (c : ChP) (h : chunkChk5 c = true) (hH : ∀ x ∈ c.holes, PSem x) : PSem c.root := by
  unfold chunkChk5 at h
  split at h
  · rename_i r hr
    refine walk_sound nFrameT (leaves5 c.pool) (c.holes.map decSt) nextP ?_ _ _ _ _ hr
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    exact hH y hy
  · exact absurd h (by simp)

/-- **the chunk theorem with T, sharp F, C, R, V**: a passing chunk proves its root from its holes -/
theorem chunk5_sound (c : ChP) (h : chunkChk5 c = true) (hH : HSem c.holes) : PSem c.root :=
  chunkChk5_sound c h hH.all

end Delta5.K6.Fast3

#print axioms Delta5.K6.Fast3.chunk5_sound
