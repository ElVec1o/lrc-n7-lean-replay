import LRSpectrumFull.Delta5.N7.AccArc

/-!
# N7.AccFreeTop: task group C (free-top constants), FABLE_N7 LEAN_TASKS section C (only the easy parts)

`FreeTop m ℓ strict`; proved here: `freeTop_one` (`ℓ = 2/9`).  `freeTop_two`, `freeTop_three`, `freeTop_four` are NOT done.
No sorry, no axiom, no native_decide.  Written 2026-12-26 (Sonnet 5.5).
-/

open CoveringAtInfinity

namespace Delta5.N7acc

/-- `m` runners with speeds `≥ c` and arbitrary phases cannot cover a closed interval of length `ℓ / c`. -/
def FreeTop (m : ℕ) (ℓ : ℝ) (strict : Bool) : Prop :=
  ∀ (c : ℝ) (v X : Fin m → ℝ) (s e : ℝ), 0 < c → (∀ i, c ≤ v i) →
    (if strict then ℓ < c * (e - s) else ℓ ≤ c * (e - s)) →
    ∃ τ, s ≤ τ ∧ τ ≤ e ∧ ∀ i, 1 / 9 ≤ nd (X i + τ * v i)

theorem freeTop_one : FreeTop 1 (2 / 9) false := by
  intro c v X s e hc hv hlen
  simp only [Bool.false_eq_true, if_false] at hlen
  have hes : s < e := by
    by_contra hh; push_neg at hh
    nlinarith
  have hv0 : 0 < v 0 := lt_of_lt_of_le hc (hv 0)
  have hlen' : 2 / 9 ≤ v 0 * (e - s) := le_trans hlen (mul_le_mul_of_nonneg_right (hv 0) (by linarith))
  obtain ⟨τ', h1, h2, h3⟩ := tail_good (v 0) (s + X 0 / v 0) (e + X 0 / v 0) (s + X 0 / v 0) (e + X 0 / v 0) hv0
    le_rfl le_rfl (by linarith) (by have : e + X 0 / v 0 - (s + X 0 / v 0) = e - s := by ring
                                    rw [this]; exact hlen')
  refine ⟨τ' - X 0 / v 0, by linarith, by linarith, ?_⟩
  intro i
  have hi : i = 0 := Subsingleton.elim _ _
  subst hi
  have : X 0 + (τ' - X 0 / v 0) * v 0 = v 0 * τ' := by field_simp; ring
  rw [this]; exact h3

end Delta5.N7acc

#print axioms Delta5.N7acc.freeTop_one
