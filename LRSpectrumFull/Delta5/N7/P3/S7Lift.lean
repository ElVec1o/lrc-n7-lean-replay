import LRSpectrumFull.Delta5.K7.Tiles

/-!
# N7.P3.S7Lift: `St7R l → St 6 l` (LEAN_P3, 2026-12-27; WRITTEN, NOT COMPILED)

The certified K = 7 statement `St7R S7` has SIX free runners with `v 0 ≤ 59/5`.  The P3 strip has FIVE free runners (`z_3 .. z_7`),
and `z_3 / z_2` is unbounded there, so `St7R` cannot be applied by dropping a runner.  Instead add a DUMMY runner in front:
`v' 0 = 1`, `X' 0 = 0` (a copy of the base runner at phase 0).  Then `v' 0 ≤ 59/5` and `v'` is monotone and `≥ 1`, so `St7R l`
applies; its conclusion gives all six runners good, in particular the five real ones (`Fin.succ`), which is `St 6 l`.
The dummy runner is only an instrument: nothing about it is used afterwards.
-/

open CoveringAtInfinity

namespace Delta5.P3

theorem st6_of_st7R {l : List (ℕ × ℤ)} (h : Delta5.K7.St7R l) : Delta5.K7.St 6 l := by
  intro v X hv hvm
  let v' : Fin 6 → ℝ := Fin.cons (1 : ℝ) v
  let X' : Fin 6 → ℝ := Fin.cons (0 : ℝ) X
  have hv' : ∀ i, 1 ≤ v' i := by
    intro i
    refine Fin.cases ?_ (fun i' => ?_) i
    · show (1 : ℝ) ≤ 1
      exact le_rfl
    · show (1 : ℝ) ≤ v i'
      exact hv i'
  have hvm' : Monotone v' := by
    intro i j hij
    revert hij
    refine Fin.cases ?_ (fun i' => ?_) i
    · intro _
      show (1 : ℝ) ≤ v' j
      exact hv' j
    · refine Fin.cases ?_ (fun j' => ?_) j
      · intro hij
        exact absurd hij (by simp [Fin.le_def])
      · intro hij
        show v i' ≤ v j'
        exact hvm (Fin.succ_le_succ_iff.1 hij)
  have h0 : v' 0 ≤ 59 / 5 := by
    show (1 : ℝ) ≤ 59 / 5
    norm_num
  obtain ⟨e, he, τ, t1, t2, hg⟩ := h v' X' hv' hvm' h0
  refine ⟨e, he, τ, t1, t2, fun i => ?_⟩
  have := hg i.succ
  first
  | exact this
  | simpa [v', X', Fin.cons_succ] using this

end Delta5.P3
