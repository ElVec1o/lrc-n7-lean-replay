import LRSpectrumFull.Delta5.K5.Assembly
import LRSpectrumFull.Delta5.K5.Data.PFSkel

/-!
# K5.Data.PF16Gen: generic chunked assembly of the `[16,32]` slab (LEAN_PF16, 2026-12-26)

Data-independent (no certificate), all proved.  Compare `PF32Asm.slabInf32_chunked`; differences: the X boxes are
taken as `BoxStmt (xcons x)` (the interface of `Packed.box_hit` / `K5.CLeaf` tile theorems, via `xbox_of_box`),
the root is `root1632`, and the group data are arbitrary (the node list is any `lems`, so a hierarchical
assembly over thousands of group modules can supply `lems` as a concatenation).

* `wfXB`/`wfX_all`      : `WfX x` for every region of a list is a Boolean `decide +kernel` fact (`WfX` discharge);
* `wfNodeB_sound`       : `WfNode` of a chunk node as a Boolean;
* `group_sem`           : one group module's kernel fact `itemsChk tbl xs g = true` gives `NodeSem` of all its nodes;
* `slab1632_of_chunks`  : `K5Slab 16 32` from the pin statements `StD 9 4`, the tile box theorems, the derived-table
                          check `witChk`, `NodeSem` of all chunk nodes, and the skeleton check.
-/

open CoveringAtInfinity

namespace Delta5.Plan.K5

def wfQB (a : Q) : Bool := decide (0 < a.2)

def wfXB (x : XBox) : Bool :=
  wfQB x.1 && wfQB x.2.1 && wfQB x.2.2.1 && wfQB x.2.2.2.1 && wfQB x.2.2.2.2.1 && wfQB x.2.2.2.2.2

theorem wfXB_sound (x : XBox) (h : wfXB x = true) : WfX x := by
  unfold wfXB wfQB at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6⟩

theorem wfX_of_all {xs : List XBox} (h : xs.all wfXB = true) : ∀ x ∈ xs, WfX x :=
  fun x hx => wfXB_sound x (List.all_eq_true.1 h x hx)

def wfNodeB (b : Node) : Bool :=
  decide (0 < b.l1.2) && decide (0 < b.h1.2) && decide (0 < b.l2.2) && decide (0 < b.h2.2) && decide (0 < b.c0.2) &&
    (match b.c1 with | none => true | some c => decide (0 < c.2))

theorem wfNodeB_sound (b : Node) (h : wfNodeB b = true) : WfNode b := by
  unfold wfNodeB at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  refine ⟨h1, h2, h3, h4, h5, fun c hc => ?_⟩
  rw [hc] at h6
  simpa using h6

/-- one group module: its Boolean kernel fact and the well-formedness of its nodes give `NodeSem` of every node -/
theorem group_sem (tbl : List (List Entry)) (xs : List XBox) (ht : ∀ l ∈ tbl, StD 9 4 l)
    (hx : ∀ x ∈ xs, WfX x ∧ XBoxSem x) (g : List Item) (hw : (g.all fun it => wfNodeB it.1) = true)
    (hg : itemsChk tbl xs g = true) : ∀ b ∈ g.map Prod.fst, NodeSem b := by
  intro b hb
  obtain ⟨it, hit, rfl⟩ := List.mem_map.1 hb
  exact itemsChk_sound tbl xs ht hx g (fun it' h' => wfNodeB_sound _ (List.all_eq_true.1 hw it' h')) hg it hit

theorem nodesSem_append {a b : List Node} (ha : ∀ x ∈ a, NodeSem x) (hb : ∀ x ∈ b, NodeSem x) :
    ∀ x ∈ a ++ b, NodeSem x := by
  intro x hx
  rcases List.mem_append.1 hx with h | h
  · exact ha x h
  · exact hb x h

/-- all groups at once (small cases / the sample); for thousands of groups use `group_sem` + `nodesSem_append` per supergroup -/
theorem nodesSem_of_groups (tbl : List (List Entry)) (xs : List XBox) (ht : ∀ l ∈ tbl, StD 9 4 l)
    (hx : ∀ x ∈ xs, WfX x ∧ XBoxSem x) (groups : List (List Item))
    (hw : groups.all (fun g => g.all fun it => wfNodeB it.1) = true)
    (hg : ∀ g ∈ groups, itemsChk tbl xs g = true) : ∀ b ∈ groups.flatten.map Prod.fst, NodeSem b := by
  intro b hb
  simp only [List.mem_map, List.mem_flatten] at hb
  obtain ⟨it, ⟨g, hgm, hit⟩, rfl⟩ := hb
  exact group_sem tbl xs ht hx g (List.all_eq_true.1 hw g hgm) (hg g hgm) it.1 (List.mem_map.2 ⟨it, hit, rfl⟩)

/-- **`K5Slab 16 32` from the chunked certificate.**  Hypotheses are exactly: `hp` the pin statements `StD 9 4`;
`hx` the tile box theorems (`BoxStmt (xcons x)`) with `WfX`; and the kernel facts. -/
theorem slab1632_of_chunks (pins tbl : List (List Entry)) (wit : List ℕ) (xs : List XBox) (lems : List Node) (skel : List ℕ)
    (hp : ∀ l ∈ pins, StD 9 4 l) (hx : ∀ x ∈ xs, WfX x ∧ BoxStmt (xcons x))
    (hder : witChk pins tbl wit = true) (hl : ∀ b ∈ lems, NodeSem b) (hsk : skChk lems root1632 skel = true) :
    K5Slab 16 32 :=
  slab1632_of_root (skChk_sound lems hl root1632 skel wf_root1632 hsk)

/-- the same with the group theorems still to be supplied: shows where `hp`, `hx` and the group facts enter -/
theorem slab1632_of_groups (pins tbl : List (List Entry)) (wit : List ℕ) (xs : List XBox) (groups : List (List Item))
    (skel : List ℕ)
    (hp : ∀ l ∈ pins, StD 9 4 l) (hx : ∀ x ∈ xs, WfX x ∧ BoxStmt (xcons x))
    (hder : witChk pins tbl wit = true)
    (hw : groups.all (fun g => g.all fun it => wfNodeB it.1) = true)
    (hg : ∀ g ∈ groups, itemsChk tbl xs g = true)
    (hsk : skChk (groups.flatten.map Prod.fst) root1632 skel = true) : K5Slab 16 32 := by
  have ht : ∀ l ∈ tbl, StD 9 4 l := tbl_sound_w pins hp tbl wit hder
  have hx' : ∀ x ∈ xs, WfX x ∧ XBoxSem x := fun x h => ⟨(hx x h).1, xbox_of_box x (hx x h).1 (hx x h).2⟩
  exact slab1632_of_chunks pins tbl wit xs _ skel hp hx hder (nodesSem_of_groups tbl xs ht hx' groups hw hg) hsk

end Delta5.Plan.K5

#print axioms Delta5.Plan.K5.wfXB_sound
#print axioms Delta5.Plan.K5.group_sem
#print axioms Delta5.Plan.K5.slab1632_of_chunks
#print axioms Delta5.Plan.K5.slab1632_of_groups
