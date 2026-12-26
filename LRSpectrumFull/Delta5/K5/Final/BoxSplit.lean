import LRSpectrumFull.Delta5.K5.Assembly

/-!
# K5.Final.BoxSplit: sub-box assembly and list glue for `hK5` (LEAN_K5, 2026-12-27; WRITTEN, NOT COMPILED)

The only NEW soundness lemma of the K = 5 assembly is `box_split'` (a real-number case split, about 20 lines):
a box `cs` is covered when both halves `cs ++ [(i,j,p,q)]` (`z_i q <= p z_j`) and `cs ++ [(j,i,q,p)]`
(`z_j p <= q z_i`) are covered.  Everything else in `K5.Final.*` is list bookkeeping over EXISTING theorems
(`slab_of_box`, `xbox_of_box`, `slab89_of_boxes`, `slab1632_of_top`, `PF32.slabInf32_chunked`, `tbl_sound_w`, `K5_of_slabs`).
-/

open CoveringAtInfinity

/-- `Node` has no `DecidableEq` in `Plan/K5/PF.lean`; the PF16 assembly decides list equalities of nodes by `decide +kernel`. -/
deriving instance DecidableEq for Delta5.Plan.K5.Node

namespace Delta5.K5

open Delta5.Plan.K5

/-- NEW (about 20 lines): split a region list along one inequality.  `pkcut` emits one application per split node above the
sub-box cut; the equations `hc1`, `hc2` are closed by `rfl` because the lists are written out literally. -/
theorem box_split' (cs cs1 cs2 : List (ℕ × ℕ × ℕ × ℕ)) (i j p q : ℕ)
    (hc1 : cs1 = cs ++ [(i, j, p, q)]) (hc2 : cs2 = cs ++ [(j, i, q, p)])
    (h1 : BoxStmt cs1) (h2 : BoxStmt cs2) : BoxStmt cs := by
  unfold BoxStmt at h1 h2 ⊢
  intro z hz0 hpos hc
  rcases le_total (z i * (q : ℝ)) ((p : ℝ) * z j) with h | h
  · refine h1 z hz0 hpos ?_
    intro c hc'
    rw [hc1] at hc'
    rcases List.mem_append.1 hc' with hm | hm
    · exact hc c hm
    · simp only [List.mem_singleton] at hm
      subst hm
      exact h
  · refine h2 z hz0 hpos ?_
    intro c hc'
    rw [hc2] at hc'
    rcases List.mem_append.1 hc' with hm | hm
    · exact hc c hm
    · simp only [List.mem_singleton] at hm
      subst hm
      show z j * (p : ℝ) ≤ (q : ℝ) * z i
      linarith

/-- tile boxes for a list `xs` from box theorems of a list `vals` containing it (the generated `Tiles16`/`Tiles32` instances
check the Boolean `xs.all (· ∈ vals)` by `decide +kernel`) -/
theorem boxes_of_list (xs vals : List XBox) (hv : ∀ x ∈ vals, BoxStmt (xcons x))
    (hsub : xs.all (fun x => decide (x ∈ vals)) = true) : ∀ x ∈ xs, BoxStmt (xcons x) := by
  intro x hx
  have := List.all_eq_true.1 hsub x hx
  exact hv x (of_decide_eq_true this)

/-- St pins from proved lines (the generated `PinsGlue` instances check `pins.all (· ∈ lines)` by `decide +kernel`) -/
theorem pins_of_list (pins lines : List (List Entry)) (hv : ∀ l ∈ lines, StD 9 4 l)
    (hsub : pins.all (fun l => decide (l ∈ lines)) = true) : ∀ l ∈ pins, StD 9 4 l := by
  intro l hl
  have := List.all_eq_true.1 hsub l hl
  exact hv l (of_decide_eq_true this)

/-- the nine slab statements and the infinite slab give `AllSlabs5` (the tail of `CaseKs5_of_data`, with `[16,32]` and `[32,inf)`
supplied as statements) -/
theorem K5_all_slabs
    (hz : ∀ lo ∈ [9, 10, 11, 12, 13, 14, 15], BoxStmt (slabCons lo (lo + 1)))
    (h89 : BoxStmt (z4cons 8 9) ∧ BoxStmt (z4cons 9 17) ∧ BoxStmt (z4cons 17 64) ∧ BoxStmt (z4inf 64))
    (h1632 : K5Slab 16 32) (hinf : K5SlabInf 32) : AllSlabs5 := by
  refine ⟨?_, hinf⟩
  intro p hp
  simp only [slabPairs, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact slab89_of_boxes h89.1 h89.2.1 h89.2.2.1 h89.2.2.2
  · exact slab_of_box 9 10 (hz 9 (by simp))
  · exact slab_of_box 10 11 (hz 10 (by simp))
  · exact slab_of_box 11 12 (hz 11 (by simp))
  · exact slab_of_box 12 13 (hz 12 (by simp))
  · exact slab_of_box 13 14 (hz 13 (by simp))
  · exact slab_of_box 14 15 (hz 14 (by simp))
  · exact slab_of_box 15 16 (hz 15 (by simp))
  · exact h1632

end Delta5.K5

#print axioms Delta5.K5.box_split'
#print axioms Delta5.K5.boxes_of_list
#print axioms Delta5.K5.pins_of_list
#print axioms Delta5.K5.K5_all_slabs
