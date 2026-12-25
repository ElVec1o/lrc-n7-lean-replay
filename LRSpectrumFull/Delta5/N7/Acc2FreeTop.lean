import LRSpectrumFull.Delta5.N7.AccArc
import LRSpectrumFull.Delta5.New.A.ThreeFree
import LRSpectrumFull.Delta5.New.A.TwoRunners

/-!
# N7.Acc2FreeTop: free-top constants with arbitrary phases (FABLE_N7 LEAN_TASKS section C)

`FT m ℓ strict` is the statement `FreeTop` of `AccFreeTop.lean` (same shape; renamed to avoid a clash because
`AccFreeTop` has no compiled olean).  Proved: `ft_two` (`4/9`, strict form; even `4/9 ≤` holds) and `ft_three` (`44/63`),
from `Delta5.New.A.two_bound` and `three_free` (no new hard argument).  `ft_four` is NOT done.
No sorry, no axiom, no native_decide.  Written 2026-12-26 (Sonnet 5.5).
-/

open CoveringAtInfinity Delta5.New.A

namespace Delta5.N7acc

def FT (m : ℕ) (ℓ : ℝ) (strict : Bool) : Prop :=
  ∀ (c : ℝ) (v X : Fin m → ℝ) (s e : ℝ), 0 < c → (∀ i, c ≤ v i) →
    (if strict then ℓ < c * (e - s) else ℓ ≤ c * (e - s)) →
    ∃ τ, s ≤ τ ∧ τ ≤ e ∧ ∀ i, 1 / 9 ≤ nd (X i + τ * v i)

/-- a bad position of runner `(v, X)` at time `τ` is a bad point of the scaled arc system at `y = c τ`. -/
lemma bad_phase {c v X τ : ℝ} (hc : 0 < c) (hv : 0 < v) (h : nd (X + τ * v) < 1 / 9) :
    Bad (c / v) (-(X * c / v)) (c * τ) := by
  obtain ⟨k, hk⟩ := nd_lt_iff.1 h
  refine ⟨k, ?_⟩
  have hp : 0 < c / v := div_pos hc hv
  have e : c * τ - -(X * c / v) - (k : ℝ) * (c / v) = c / v * (X + τ * v - k) := by
    field_simp
    ring
  rw [e, abs_mul, abs_of_pos hp]
  have := mul_lt_mul_of_pos_left hk hp
  linarith

lemma good_phase {c v X τ : ℝ} (hc : 0 < c) (hv : 0 < v) (h : ¬ Bad (c / v) (-(X * c / v)) (c * τ)) :
    1 / 9 ≤ nd (X + τ * v) := by
  by_contra hh; push_neg at hh; exact h (bad_phase hc hv hh)

lemma p_le_one {c v : ℝ} (hc : 0 < c) (hcv : c ≤ v) : c / v ≤ 1 :=
  (div_le_one (lt_of_lt_of_le hc hcv)).2 hcv

theorem ft_two : FT 2 (4 / 9) true := by
  intro c v X s e hc hv hlen
  simp only [if_true] at hlen
  have hv0 : ∀ i, 0 < v i := fun i => lt_of_lt_of_le hc (hv i)
  have hse : s ≤ e := by
    by_contra h; push_neg at h
    have := mul_neg_of_pos_of_neg hc (sub_neg.2 h); linarith
  by_contra hno
  push_neg at hno
  -- every τ in [s,e] is bad for runner 0 or runner 1
  have hcov : ∀ τ, s ≤ τ → τ ≤ e → nd (X 0 + τ * v 0) < 1 / 9 ∨ nd (X 1 + τ * v 1) < 1 / 9 := by
    intro τ h1 h2
    obtain ⟨i, hi⟩ := hno τ h1 h2
    fin_cases i
    · left; simpa using hi
    · right; simpa using hi
  have hu : c * s ≤ c * e := mul_le_mul_of_nonneg_left hse hc.le
  have p0 := p_le_one hc (hv 0)
  have p1 := p_le_one hc (hv 1)
  have hq0 : 0 < c / v 0 := div_pos hc (hv0 0)
  have hq1 : 0 < c / v 1 := div_pos hc (hv0 1)
  have key : ∀ (i j : Fin 2), c / v j ≤ c / v i →
      (∀ τ, s ≤ τ → τ ≤ e → nd (X i + τ * v i) < 1 / 9 ∨ nd (X j + τ * v j) < 1 / 9) → False := by
    intro i j hji hc2
    have := two_bound (p := c / v i) (θ := -(X i * c / v i)) (q := c / v j) (φ := -(X j * c / v j))
      (u := c * s) (w := c * e) (huw := hu) (hq := div_pos hc (hv0 j)) (hqp := hji)
      (fun y hy1 hy2 => by
        have hτ : y / c = y / c := rfl
        have hy : c * (y / c) = y := by field_simp
        have hb1 : s ≤ y / c := by rw [le_div_iff₀ hc]; linarith [mul_comm c s]
        have hb2 : y / c ≤ e := by rw [div_le_iff₀ hc]; linarith [mul_comm c e]
        rcases hc2 (y / c) hb1 hb2 with h | h
        · left; have := bad_phase hc (hv0 i) h; rwa [hy] at this
        · right; have := bad_phase hc (hv0 j) h; rwa [hy] at this)
    have hpi : c / v i ≤ 1 := p_le_one hc (hv i)
    nlinarith
  rcases le_total (c / v 1) (c / v 0) with h | h
  · exact key 0 1 h hcov
  · exact key 1 0 h (fun τ a b => (hcov τ a b).symm)

theorem ft_three : FT 3 (44 / 63) false := by
  intro c v X s e hc hv hlen
  simp only [Bool.false_eq_true, if_false] at hlen
  have hv0 : ∀ i, 0 < v i := fun i => lt_of_lt_of_le hc (hv i)
  have hse : s ≤ e := by
    by_contra h; push_neg at h
    have := mul_neg_of_pos_of_neg hc (sub_neg.2 h); linarith
  obtain ⟨y, hy1, hy2, hy⟩ := three_free (fun i => c / v i) (fun i => -(X i * c / v i))
    (fun i => div_pos hc (hv0 i)) (fun i => p_le_one hc (hv i)) (a := c * s) (b := c * e) (by linarith)
  have hyc : c * (y / c) = y := by field_simp
  refine ⟨y / c, ?_, ?_, fun i => ?_⟩
  · rw [le_div_iff₀ hc]; linarith [mul_comm c s]
  · rw [div_le_iff₀ hc]; linarith [mul_comm c e]
  · exact good_phase hc (hv0 i) (by rw [hyc]; exact hy i)

end Delta5.N7acc

#print axioms Delta5.N7acc.ft_two
#print axioms Delta5.N7acc.ft_three
