import LRSpectrumFull.CoveringAtInfinity
import LRSpectrumFull.GoNUpstream

/-!
# Seven speeds, part 0: basic facts

Definitions and elementary lemmas shared by the proof that `riffordN 7` is finite (`Delta5.N7.Main`).
Extracted from the former `Delta5/TiltBound.lean`, keeping only what that proof uses: the conditional
Theorems C' and X of that file are not needed and are not reproduced here.

No `sorry`, no `native_decide`, no axiom.
-/

open CoveringAtInfinity

namespace Delta5.N7

/-- A primitive set of `d + 1` positive integer speeds. -/
def PrimSet (d : ℕ) (S : Finset ℕ) : Prop :=
  S.card = d + 1 ∧ (∀ x ∈ S, 0 < x) ∧ S.gcd id = 1

/-- `S` has tilt constant at least `η` at level `1/(d+2)`. -/
def TiltGe (η : ℝ) (d : ℕ) (S : Finset ℕ) : Prop :=
  ∃ t : ℝ, 0 < t ∧ t ≤ 1 / 2 ∧ ∀ v ∈ S, delta d + η * t ≤ nd (t * (v : ℝ))

/-- The consecutive eight speeds. -/
def consec8 : Finset ℕ := {1, 2, 3, 4, 5, 6, 7, 8}

lemma nd_le_abs (x : ℝ) : nd x ≤ |x| := by
  unfold nd
  simpa using round_le x 0

lemma nd_add_int (x : ℝ) (k : ℤ) : nd (x + k) = nd x := by
  unfold nd
  rw [round_add_intCast]; push_cast; ring_nf

/-- Residue bound: if `m % D = a` with `j ≤ a ≤ D - j` then `j/D ≤ ‖m/D‖`. -/
lemma le_nd_div (D : ℕ) (hD : 0 < D) (m : ℤ) (j : ℤ) (h1 : j ≤ m % (D : ℤ))
    (h2 : m % (D : ℤ) ≤ D - j) : (j : ℝ) / D ≤ nd ((m : ℝ) / D) := by
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have hDz : (0 : ℤ) < D := by exact_mod_cast hD
  unfold nd
  set k := round ((m : ℝ) / D)
  have e : (m : ℝ) / D - k = ((m - k * D : ℤ) : ℝ) / D := by
    push_cast; field_simp
  rw [e, abs_div, abs_of_pos hD']
  refine div_le_div_of_nonneg_right ?_ hD'.le
  have hmod : (m - k * D) % (D : ℤ) = m % (D : ℤ) := Int.sub_mul_emod_self_right _ _ _
  have key : j ≤ |m - k * D| := by
    rcases le_or_gt 0 (m - k * D) with h | h
    · rw [abs_of_nonneg h]
      have : (m - k * D) % (D : ℤ) ≤ m - k * D := by
        have h3 := Int.emod_add_mul_ediv (m - k * D) D
        have h4 := Int.ediv_nonneg h hDz.le
        nlinarith
      omega
    · rw [abs_of_neg h]
      have : m - k * D + D ≤ (m - k * D) % (D : ℤ) := by
        have h3 := Int.emod_add_mul_ediv (m - k * D) D
        have h4 : (m - k * D) / (D : ℤ) < 0 := Int.ediv_neg_of_neg_of_pos h hDz
        nlinarith
      omega
  exact_mod_cast key

lemma delta_pos' (d : ℕ) : 0 < delta d := by unfold delta; positivity

/-- A time with `‖t‖ ≥ δ` and `‖t z_i‖ ≥ δ`, `0 ≤ t ≤ N`, gives covering in `N` rounds. -/
lemma covered_of_time {d N : ℕ} {z : Fin d → ℝ} (hz : ∀ i, 0 ≤ z i) {t : ℝ} (t0 : 0 ≤ t)
    (tN : t ≤ N) (h0 : delta d ≤ nd t) (h : ∀ i, delta d ≤ nd (t * z i)) :
    Covered N (delta d) z := by
  obtain ⟨k, h1, h2⟩ := mem_K_of_le_nd t0 h0
  refine ⟨t, ⟨k, ?_, h1, h2⟩, fun i => mem_K_of_le_nd (mul_nonneg t0 (hz i)) (h i)⟩
  have : (k : ℝ) < N := by have := delta_pos' d; linarith
  exact_mod_cast this

end Delta5.N7
