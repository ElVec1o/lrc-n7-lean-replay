/-
  Delta5/New/C/FAT56h: ROUND7/WOW_A/PROOFS.md Corollary 2e for d = 5, 6 with `riffordN 5 = 2`
  and `riffordN 6 = 2` as HYPOTHESES, so that the heavy RiffordN5 / RiffordN6C chains are not
  imported (the unconditional `New/B/FAT56.lean` went over the 8000 MB ceiling twice).
  Discharge later with `RiffordN5.riffordN_five` and `RiffordN6C.riffordN_six`.
  Written 2026-12-25 by the LEAN_NEW_C seat, NOT YET COMPILED.

  Imports: LRSpectrumFull.Delta5.New.B.Corner (olean present in .lake/build/.../New/B/).
-/
import LRSpectrumFull.Delta5.New.B.Corner

open CoveringAtInfinity (riffordN delta)

namespace Delta5.NewC

theorem fat2_five_h (h5 : riffordN 5 = 2) (e : Fin 5 → ℝ) (he : ∀ i, 0 ≤ e i) :
    Delta5.NewB.FATat 2 (delta 5) e :=
  Delta5.NewB.fat_of_riffordN (N := 2) h5 e he

theorem fat2_six_h (h6 : riffordN 6 = 2) (e : Fin 6 → ℝ) (he : ∀ i, 0 ≤ e i) :
    Delta5.NewB.FATat 2 (delta 6) e :=
  Delta5.NewB.fat_of_riffordN (N := 2) h6 e he

end Delta5.NewC
