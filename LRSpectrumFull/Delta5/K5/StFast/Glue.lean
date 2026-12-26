import LRSpectrumFull.Delta5.K5.St9.StBridge
import LRSpectrumFull.Delta5.K5.StFast.Dec

/-!
# StFast.Glue: from the Boolean group check to `StD 9` (LEAN_STLOAD, 2026-12-26)

`st_of_fast` is `st_of_bundle` with its hypotheses replaced by what the fast loader delivers:
one Boolean `allB … = true` (kernel evaluation, one theorem per group of slices), the length equation, and
ONE Boolean for the root cell.  No global cells (`G = noCells`).
-/

open Set RiffordN6D9 RiffordN6D9.Ck Delta5.Plan.K5

namespace Delta5.K5.StFast

/-- the root test as one Boolean: cell 0 exists and all its rows are base rows -/
def rootB (S : Stmt) (cells : List (List (List Int))) : Bool :=
  match nthO cells 0 with
  | some c0 => rootOK S c0
  | none => false

theorem st_of_fast {f : ℕ} (hf : 2 ≤ f) {l : List (ℕ × ℤ)} (hT : TabOK (stList f l))
    {cells : List (List (List Int))} {ds : List (List ℕ)}
    (hok : allB (stList f l) noCells 0 cells 0 ds = true) (hlen : ds.length = cells.length)
    (hroot : rootB (stList f l) cells = true) : Delta5.Plan.K5.StD 9 (f - 1) l := by
  have hglob : ∀ k c, 0 ≤ k → nthO noCells k = some c → Cov (stList f l) c := by
    intro k c _ h
    cases k <;> simp [noCells, nthO] at h
  unfold rootB at hroot
  cases h0 : nthO cells 0 with
  | none => simp [h0] at hroot
  | some c0 =>
    rw [h0] at hroot
    exact st_of_bundle hf hT (allB_sound _ _ _ _ ds 0 hok) hlen hglob h0 hroot

end Delta5.K5.StFast

#print axioms Delta5.K5.StFast.st_of_fast
