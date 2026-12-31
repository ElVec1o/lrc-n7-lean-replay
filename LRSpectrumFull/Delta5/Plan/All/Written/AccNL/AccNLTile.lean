import LRSpectrumFull.Delta5.Plan.All.Written.AccNL.AccNLZone
import LRSpectrumFull.Delta5.Plan.All.Tiling.Final

/-!
# Written.AccNL.AccNLTile: the 12 cells of `HypAccNL`, the tiling lemma, and `hAccNL_of_boxes`
(HACC_NOLEFTOVER, Sonnet 5.5, 2026-12-31.  WRITTEN, NOT COMPILED.  NO `sorry`.)

Cells (closed boxes; the certificates are half-open, closed membership is weaker, as for p1Boxes):
* `A1Box k` = z1 in [5,6],  z2 in [k,k+1], z3 in [k,32],   k = 8..13   (K6_FABLE_IMPL cells c5_8..c5_13, new policy, 11,266,607 nodes)
* `A2Box k` = z1 in [1,8],  z2 in [k,k+1], z3 in [32,inf), k = 8..13   (K6_ROUTE_C region A, old policy `hk6`, 684,970 nodes)
`accNLBoxes` is the list of the 12 cells UNCHUNKED.  When the CI plan chunks them (as for P1) the list is replaced by the chunk list and
`accNL_tiling` by a chunk-level tiling; the statement of `hAccNL_of_boxes` is unchanged.  The semantic part (`b.node` for each cell) is
the CI-replayed statement (same shape as HypP1/HypP2); it is the hypothesis `HypAccNLBoxes` here.
-/

open CoveringAtInfinity Delta5.Plan.All Delta5.K6

namespace Delta5.WrittenT
open Delta5.Written

def A1Box (k : ℕ) : Box3 := ⟨5, 6, (k : ℚ), (k : ℚ) + 1, (k : ℚ), some 32⟩
def A2Box (k : ℕ) : Box3 := ⟨1, 8, (k : ℚ), (k : ℚ) + 1, 32, none⟩

def accNLBoxes : List Box3 :=
  (List.range 6).map (fun i => A1Box (8 + i)) ++ (List.range 6).map (fun i => A2Box (8 + i))

theorem accNLBoxes_length : accNLBoxes.length = 12 := by simp [accNLBoxes]

theorem A1Box_mem {k : ℕ} (h8 : 8 ≤ k) (h13 : k ≤ 13) : A1Box k ∈ accNLBoxes := by
  unfold accNLBoxes
  apply List.mem_append_left
  rw [List.mem_map]
  exact ⟨k - 8, List.mem_range.2 (by omega), by rw [show 8 + (k - 8) = k by omega]⟩

theorem A2Box_mem {k : ℕ} (h8 : 8 ≤ k) (h13 : k ≤ 13) : A2Box k ∈ accNLBoxes := by
  unfold accNLBoxes
  apply List.mem_append_right
  rw [List.mem_map]
  exact ⟨k - 8, List.mem_range.2 (by omega), by rw [show 8 + (k - 8) = k by omega]⟩

theorem A1Box_memT (k : ℕ) (w : Fin 7 → ℝ) (h0 : 5 ≤ w 0) (h0' : w 0 < 11 / 2)
    (h1 : (k : ℝ) ≤ w 1) (h1' : w 1 < (k : ℝ) + 1) (h2 : (k : ℝ) ≤ w 2) (h2' : w 2 < 32) :
    BoxMemT (A1Box k) w := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [A1Box]; push_cast; linarith
  · simp only [A1Box]; push_cast; linarith
  · simp only [A1Box]; push_cast; linarith
  · simp only [A1Box]; push_cast; linarith
  · simp only [Box3.okz, A1Box]; push_cast; exact ⟨h2, by linarith⟩

theorem A2Box_memT (k : ℕ) (w : Fin 7 → ℝ) (h0 : 1 ≤ w 0) (h0' : w 0 < 11 / 2)
    (h1 : (k : ℝ) ≤ w 1) (h1' : w 1 < (k : ℝ) + 1) (h2 : 32 ≤ w 2) :
    BoxMemT (A2Box k) w := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [A2Box]; push_cast; linarith
  · simp only [A2Box]; push_cast; linarith
  · simp only [A2Box]; push_cast; linarith
  · simp only [A2Box]; push_cast; linarith
  · simp only [Box3.okz, A2Box]; push_cast; exact h2

/-- the tiling: every point of the `HypAccNL` region lies in a closed cell (pure reals, no certificate) -/
theorem accNL_tiling (w : Fin 7 → ℝ) (h0 : 1 ≤ w 0) (h1 : w 0 < 11 / 2) (h2 : 8 ≤ w 1) (h3 : w 1 < 14)
    (h4 : w 1 ≤ w 2) (hc : 5 ≤ w 0 ∨ 32 ≤ w 2) : ∃ b ∈ accNLBoxes, BoxMemT b w := by
  have hk0 : ((⌊w 1⌋₊ : ℕ) : ℝ) ≤ w 1 := Nat.floor_le (by linarith)
  have hk1 : w 1 < ((⌊w 1⌋₊ : ℕ) : ℝ) + 1 := Nat.lt_floor_add_one _
  have hk8 : 8 ≤ ⌊w 1⌋₊ := Nat.le_floor (by exact_mod_cast h2)
  have hk13 : ⌊w 1⌋₊ ≤ 13 := by
    have h : ((⌊w 1⌋₊ : ℕ) : ℝ) < 14 := by linarith
    have h' : ⌊w 1⌋₊ < 14 := by exact_mod_cast h
    omega
  by_cases h32 : 32 ≤ w 2
  · exact ⟨A2Box ⌊w 1⌋₊, A2Box_mem hk8 hk13, A2Box_memT _ w h0 h1 hk0 hk1 h32⟩
  · push_neg at h32
    have h5 : 5 ≤ w 0 := by
      rcases hc with h | h
      · exact h
      · exact absurd h (not_le.2 h32)
    exact ⟨A1Box ⌊w 1⌋₊, A1Box_mem hk8 hk13,
      A1Box_memT _ w h5 h1 hk0 hk1 (by linarith) h32⟩

/-- semantic statement of the 12 cells (to be discharged by the CI replay, same shape as `HypP1`) -/
def HypAccNLBoxes : Prop := ∀ b ∈ accNLBoxes, b.node

theorem hAccNL_of_boxes (h : HypAccNLBoxes) : HypAccNL := by
  intro w hm hw ⟨h0, h8, h14, hc⟩
  have h12 : w 1 ≤ w 2 := hm (by decide)
  obtain ⟨b, hb, hmem⟩ := accNL_tiling w (hw 0) h0 h8 h14 h12 hc
  exact box_cov (h b hb) hm hw (boxT_to_box hmem)

/-- the closing theorem with the new accounting hypothesis -/
theorem N7_of_hyps_L22_NLB (hK5 : HypK5) (hSt6 : HypSt6L26) (hSt7 : HypSt7R) (hL22 : HypStL22)
    (hAcc : HypAccNLBoxes) (hP1 : HypP1) (hP2 : HypP2) (hBand : HypBand) : riffordN 7 = 2 :=
  N7_of_hyps_L22_NL hK5 hSt6 hSt7 hL22 (hAccNL_of_boxes hAcc) hP1 hP2 hBand

end Delta5.WrittenT

#print axioms Delta5.WrittenT.accNL_tiling
#print axioms Delta5.WrittenT.N7_of_hyps_L22_NLB
