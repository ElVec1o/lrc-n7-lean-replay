import LRSpectrumFull.Delta5.K5.Data.PF16Gen
import LRSpectrumFull.Delta5.K5.Data.PF16Sk2
import LRSpectrumFull.Delta5.K5.Data.PF16Tab

/-!
# K5.Data.PF16Disch: hypotheses of the chunked `[16,32]` slab that ARE provable now (LEAN_PF16, 2026-12-26)

* `xs_wf`, `xs_wfX`   : `WfX` for all 178 tile regions (Boolean `decide +kernel`);
* `piece_sem`         : a skeleton piece (its Boolean `skChk2` check plus `NodeSem` of its chunk nodes) gives `NodeSem` of its root;
* `slab1632_of_top`   : `K5Slab 16 32` from `NodeSem` of the piece roots and the top skeleton check.
Not provable from existing Lean (data missing): `StD 9 4` of the 587 pins (only one St(5) list is proved, see `PF16DischSt`),
`BoxStmt (xcons x)` for the 178 tiles, and the 3,890 group theorems.
-/

open CoveringAtInfinity

namespace Delta5.Plan.K5

theorem xs_wf : PF16.xs.all wfXB = true := by decide +kernel

theorem xs_wfX : ∀ x ∈ PF16.xs, WfX x := wfX_of_all xs_wf

theorem piece_sem (nodes : List Node) (root : Node) (toks : List ℕ) (hl : ∀ x ∈ nodes, NodeSem x)
    (hw : wfNodeB root = true) (h : skChk2 nodes root toks = true) : NodeSem root :=
  skChk2_sound nodes hl root toks (wfNodeB_sound root hw) h

theorem slab1632_of_top (roots : List Node) (toks : List ℕ) (hl : ∀ r ∈ roots, NodeSem r)
    (h : skChk2 roots root1632 toks = true) : K5Slab 16 32 :=
  slab1632_of_chunks2 roots toks hl h

end Delta5.Plan.K5

#print axioms Delta5.Plan.K5.xs_wfX
#print axioms Delta5.Plan.K5.piece_sem
#print axioms Delta5.Plan.K5.slab1632_of_top
