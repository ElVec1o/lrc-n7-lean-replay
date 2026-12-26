import LRSpectrumFull.Delta5.K6.Fast3.PQ
import LRSpectrumFull.Delta5.Plan.K5.PF

/-!
# Delta5.K6.Fast3.ST5Bridge: `StL l ↔ Delta5.Plan.K5.StD 9 4 l` (LEAN_ST5USE, 2026-12-26)

The two statements are body-identical up to the cast `((9 : ℕ) : ℝ)` and `1 - 1/9 = 8/9`.  Hence a K5 St(5) proof
(`st5_of_data`, `st5_small`, the StFast route) discharges a `StL l` hypothesis of the K6 P/Q leaves, and `TblOK tbl`
follows from one `StD 9 4` theorem per table line.
-/

open CoveringAtInfinity

namespace Delta5.K6.Fast3

theorem stL_iff_stD (l : List Ent) : StL l ↔ Delta5.Plan.K5.StD 9 4 l := by
  unfold StL Delta5.Plan.K5.StD
  constructor
  · intro h w hw X
    obtain ⟨e, he, τ, h1, h2, h3⟩ := h w hw X
    exact ⟨e, he, τ, by push_cast; linarith, by push_cast; linarith, fun i => by simpa using h3 i⟩
  · intro h w hw X
    obtain ⟨e, he, τ, h1, h2, h3⟩ := h w hw X
    exact ⟨e, he, τ, by push_cast at h1; linarith, by push_cast at h2; linarith, fun i => by simpa using h3 i⟩

theorem stL_of_stD {l : List Ent} (h : Delta5.Plan.K5.StD 9 4 l) : StL l := (stL_iff_stD l).2 h

theorem tblOK_of_stD {tbl : List (List Ent)} (h : ∀ l ∈ tbl, Delta5.Plan.K5.StD 9 4 l) : TblOK tbl :=
  fun l hl => stL_of_stD (h l hl)

end Delta5.K6.Fast3

#print axioms Delta5.K6.Fast3.stL_iff_stD
#print axioms Delta5.K6.Fast3.tblOK_of_stD
