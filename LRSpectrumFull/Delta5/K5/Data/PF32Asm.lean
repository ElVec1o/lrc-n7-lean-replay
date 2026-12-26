import LRSpectrumFull.Delta5.K5.Data.PFSkel
import LRSpectrumFull.Delta5.K5.Data.PF32Tab
import LRSpectrumFull.Delta5.K5.Data.PF32Der
import LRSpectrumFull.Delta5.K5.Data.PF32Skel
import LRSpectrumFull.Delta5.K5.Data.PF32G00
import LRSpectrumFull.Delta5.K5.Data.PF32G01
import LRSpectrumFull.Delta5.K5.Data.PF32G02
import LRSpectrumFull.Delta5.K5.Data.PF32G03
import LRSpectrumFull.Delta5.K5.Data.PF32G04
import LRSpectrumFull.Delta5.K5.Data.PF32G05
import LRSpectrumFull.Delta5.K5.Data.PF32G06
import LRSpectrumFull.Delta5.K5.Data.PF32G07
import LRSpectrumFull.Delta5.K5.Data.PF32G08
import LRSpectrumFull.Delta5.K5.Data.PF32G09
import LRSpectrumFull.Delta5.K5.Data.PF32G10
import LRSpectrumFull.Delta5.K5.Data.PF32G11
import LRSpectrumFull.Delta5.K5.Data.PF32G12
import LRSpectrumFull.Delta5.K5.Data.PF32G13
import LRSpectrumFull.Delta5.K5.Data.PF32G14
import LRSpectrumFull.Delta5.K5.Data.PF32G15
import LRSpectrumFull.Delta5.K5.Data.PF32G16
import LRSpectrumFull.Delta5.K5.Data.PF32G17
import LRSpectrumFull.Delta5.K5.Data.PF32G18
import LRSpectrumFull.Delta5.K5.Data.PF32G19
import LRSpectrumFull.Delta5.K5.Data.PF32G20
import LRSpectrumFull.Delta5.K5.Data.PF32G21
import LRSpectrumFull.Delta5.K5.Data.PF32G22
import LRSpectrumFull.Delta5.K5.Data.PF32G23
import LRSpectrumFull.Delta5.K5.Data.PF32G24
import LRSpectrumFull.Delta5.K5.Data.PF32G25
import LRSpectrumFull.Delta5.K5.Data.PF32G26
import LRSpectrumFull.Delta5.K5.Data.PF32G27
import LRSpectrumFull.Delta5.K5.Data.PF32G28
import LRSpectrumFull.Delta5.K5.Data.PF32G29
import LRSpectrumFull.Delta5.K5.Data.PF32G30
import LRSpectrumFull.Delta5.K5.Data.PF32G31
import LRSpectrumFull.Delta5.K5.Data.PF32G32

/-!
# K5.Data.PF32Asm: assembly of the chunked `z_3 >= 32` certificate (LEAN_PF32_CHUNK, 2026-12-26)

`slabInf32_chunked`: `K5SlabInf 32`, given the pin statements `StD 9 4` and the X box semantics.  The kernel facts are the 33
group theorems `G??.chk`, `PF32.derived`, `skel_chk` and `wf_all`.
-/

open CoveringAtInfinity

namespace Delta5.Plan.K5.PF32
open Delta5.Plan.K5

def groups : List (List Item) := [G00.items, G01.items, G02.items, G03.items, G04.items, G05.items, G06.items, G07.items, G08.items, G09.items, G10.items, G11.items, G12.items, G13.items, G14.items, G15.items, G16.items, G17.items, G18.items, G19.items, G20.items, G21.items, G22.items, G23.items, G24.items, G25.items, G26.items, G27.items, G28.items, G29.items, G30.items, G31.items, G32.items]

def lems : List Node := groups.flatten.map Prod.fst

def wfB (b : Node) : Bool :=
  decide (0 < b.l1.2) && decide (0 < b.h1.2) && decide (0 < b.l2.2) && decide (0 < b.h2.2) && decide (0 < b.c0.2) &&
    (match b.c1 with | none => true | some c => decide (0 < c.2))

theorem wfB_sound (b : Node) (h : wfB b = true) : WfNode b := by
  unfold wfB at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  refine ⟨h1, h2, h3, h4, h5, fun c hc => ?_⟩
  rw [hc] at h6
  simpa using h6

theorem wf_all : groups.all (fun g => g.all fun it => wfB it.1) = true := by decide +kernel

theorem skel_chk : skChk lems root32 skel = true := by decide +kernel

theorem groups_chk : ∀ g ∈ groups, itemsChk tbl xs g = true := by
  intro g hg
  simp only [groups, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact G00.chk
  · exact G01.chk
  · exact G02.chk
  · exact G03.chk
  · exact G04.chk
  · exact G05.chk
  · exact G06.chk
  · exact G07.chk
  · exact G08.chk
  · exact G09.chk
  · exact G10.chk
  · exact G11.chk
  · exact G12.chk
  · exact G13.chk
  · exact G14.chk
  · exact G15.chk
  · exact G16.chk
  · exact G17.chk
  · exact G18.chk
  · exact G19.chk
  · exact G20.chk
  · exact G21.chk
  · exact G22.chk
  · exact G23.chk
  · exact G24.chk
  · exact G25.chk
  · exact G26.chk
  · exact G27.chk
  · exact G28.chk
  · exact G29.chk
  · exact G30.chk
  · exact G31.chk
  · exact G32.chk

/-- **`z_3 >= 32` from the chunked certificate.** -/
theorem slabInf32_chunked (hp : ∀ l ∈ pins, StD 9 4 l) (hx : ∀ x ∈ xs, WfX x ∧ XBoxSem x) : K5SlabInf 32 := by
  have ht : ∀ l ∈ tbl, StD 9 4 l := tbl_sound_w pins hp tbl wit derived
  have hl : ∀ b ∈ lems, NodeSem b := by
    intro b hb
    simp only [lems, List.mem_map, List.mem_flatten] at hb
    obtain ⟨it, ⟨g, hg, hit⟩, rfl⟩ := hb
    have hw : ∀ it ∈ g, WfNode it.1 := by
      intro it' hit'
      have := List.all_eq_true.1 wf_all g hg
      exact wfB_sound _ (List.all_eq_true.1 this it' hit')
    exact itemsChk_sound tbl xs ht hx g hw (groups_chk g hg) it hit
  exact slabInf_of_root (skChk_sound lems hl root32 skel wf_root32 skel_chk)

end Delta5.Plan.K5.PF32

#print axioms Delta5.Plan.K5.PF32.slabInf32_chunked
