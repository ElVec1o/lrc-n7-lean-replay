import Mathlib

/-!
# N7.AccFarkas: task group F (Farkas leaf, Lemma FK), FABLE_N7 PROOFS section 4

`fkOK` is the executable certificate check (integer rows, integer multipliers, sparse list of `(row index, multiplier)`),
`fkOK_sound` its soundness on the cube `[0,1]^nv`.  The sandwich lemma SW (if direction) is also here.
Mathlib only.  No sorry, no axiom, no native_decide.  Written 2026-12-26 (Sonnet 5.5).
-/

namespace Delta5.N7acc

/-- coefficient `v` of an integer row (constant term first), zero outside the list -/
def cf (r : List ℤ) (v : ℕ) : ℤ := r.getD v 0

/-- affine form with coefficients `f` on `x_0 .. x_{nv-1}` -/
def lin (nv : ℕ) (f : ℕ → ℤ) (x : ℕ → ℝ) : ℝ :=
  (f 0 : ℝ) + ∑ v ∈ Finset.range nv, (f (v + 1) : ℝ) * x v

def evalRow (nv : ℕ) (r : List ℤ) (x : ℕ → ℝ) : ℝ := lin nv (cf r) x

lemma lin_add (nv : ℕ) (f g : ℕ → ℤ) (x : ℕ → ℝ) : lin nv (fun v => f v + g v) x = lin nv f x + lin nv g x := by
  simp only [lin, Int.cast_add, add_mul, Finset.sum_add_distrib]; ring

lemma lin_sub (nv : ℕ) (f g : ℕ → ℤ) (x : ℕ → ℝ) : lin nv (fun v => f v - g v) x = lin nv f x - lin nv g x := by
  simp only [lin, Int.cast_sub, sub_mul, Finset.sum_sub_distrib]; ring

lemma lin_smul (nv : ℕ) (m : ℤ) (f : ℕ → ℤ) (x : ℕ → ℝ) : lin nv (fun v => m * f v) x = (m : ℝ) * lin nv f x := by
  simp only [lin, Int.cast_mul, mul_add, Finset.mul_sum, mul_assoc]

lemma lin_zero (nv : ℕ) (x : ℕ → ℝ) : lin nv (fun _ => 0) x = 0 := by simp [lin]

/-- combination of rows with sparse multipliers, coefficient `v` -/
def comb (rows : List (List ℤ)) (mu : List (ℕ × ℤ)) (v : ℕ) : ℤ :=
  (mu.map fun p => p.2 * cf (rows.getD p.1 []) v).sum

lemma lin_comb (nv : ℕ) (rows : List (List ℤ)) (x : ℕ → ℝ) :
    ∀ mu : List (ℕ × ℤ), lin nv (comb rows mu) x = (mu.map fun p => (p.2 : ℝ) * evalRow nv (rows.getD p.1 []) x).sum := by
  intro mu
  induction mu with
  | nil =>
    have : comb rows [] = fun _ => 0 := by funext v; simp [comb]
    rw [this, lin_zero]; simp
  | cons p ps ih =>
    have : comb rows (p :: ps) = fun v => p.2 * cf (rows.getD p.1 []) v + comb rows ps v := by
      funext v; simp [comb]
    rw [this, lin_add, lin_smul, ih]
    simp [evalRow]

/-- **Lemma FK check**: `e = d g - Σ μ_i r_i` satisfies `e_0 + Σ_v min(e_v, 0) ≥ 0`, `d > 0`, `μ_i ≥ 0`, indices in range. -/
def fkOK (nv : ℕ) (rows : List (List ℤ)) (g : List ℤ) (d : ℤ) (mu : List (ℕ × ℤ)) : Bool :=
  decide (0 < d) && mu.all (fun p => decide (0 ≤ p.2) && decide (p.1 < rows.length)) &&
  decide (0 ≤ (d * cf g 0 - comb rows mu 0) +
    ∑ v ∈ Finset.range nv, min (d * cf g (v + 1) - comb rows mu (v + 1)) 0)

lemma rows_getD_mem (rows : List (List ℤ)) (i : ℕ) (h : i < rows.length) : rows.getD i [] ∈ rows := by
  rw [List.getD_eq_getElem _ _ h]; exact List.getElem_mem h

/-- **Lemma FK (soundness)**. -/
theorem fkOK_sound (nv : ℕ) (rows : List (List ℤ)) (g : List ℤ) (d : ℤ) (mu : List (ℕ × ℤ))
    (h : fkOK nv rows g d mu = true) :
    ∀ x : ℕ → ℝ, (∀ v, 0 ≤ x v ∧ x v ≤ 1) → (∀ r ∈ rows, 0 ≤ evalRow nv r x) → 0 ≤ evalRow nv g x := by
  intro x hx hrows
  simp only [fkOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨hd, hmu⟩, hE⟩ := h
  set E : ℕ → ℤ := fun v => d * cf g v - comb rows mu v with hEdef
  have hlin : lin nv E x = (d : ℝ) * evalRow nv g x - (mu.map fun p => (p.2 : ℝ) * evalRow nv (rows.getD p.1 []) x).sum := by
    have : E = fun v => d * cf g v - comb rows mu v := rfl
    rw [this, lin_sub, lin_smul, lin_comb]; rfl
  have hsum : 0 ≤ (mu.map fun p => (p.2 : ℝ) * evalRow nv (rows.getD p.1 []) x).sum := by
    apply List.sum_nonneg
    intro t ht
    rw [List.mem_map] at ht
    obtain ⟨p, hp, rfl⟩ := ht
    have := hmu p hp
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    exact mul_nonneg (by exact_mod_cast this.1) (hrows _ (rows_getD_mem rows p.1 this.2))
  have hlow : (E 0 : ℝ) + ∑ v ∈ Finset.range nv, (((min (E (v + 1)) 0 : ℤ)) : ℝ) ≤ lin nv E x := by
    unfold lin
    have : ∑ v ∈ Finset.range nv, (((min (E (v + 1)) 0 : ℤ)) : ℝ) ≤ ∑ v ∈ Finset.range nv, (E (v + 1) : ℝ) * x v := by
      apply Finset.sum_le_sum
      intro v _
      obtain ⟨h0, h1⟩ := hx v
      rcases le_total (E (v + 1)) 0 with hn | hp
      · rw [min_eq_left hn]
        have : (E (v + 1) : ℝ) ≤ 0 := by exact_mod_cast hn
        nlinarith
      · rw [min_eq_right hp, Int.cast_zero]
        have : (0 : ℝ) ≤ E (v + 1) := by exact_mod_cast hp
        nlinarith
    linarith
  have hEz : (0 : ℝ) ≤ (E 0 : ℝ) + ∑ v ∈ Finset.range nv, (((min (E (v + 1)) 0 : ℤ)) : ℝ) := by
    have : (0 : ℤ) ≤ E 0 + ∑ v ∈ Finset.range nv, min (E (v + 1)) 0 := hE
    exact_mod_cast this
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have : 0 ≤ (d : ℝ) * evalRow nv g x := by linarith
  exact (mul_nonneg_iff_of_pos_left hdR).1 this

/-- **Lemma SW (sandwich, "if" direction)**: an affine `T` between all lower and all upper forms gives `L_a ≤ U_b`.
This is only the order-theoretic step; the checker proves `L_a ≤ T` and `T ≤ U_b` by `fkOK`. -/
theorem sandwich_pairs {α : Type*} [Preorder α] (ls us : List α) (T : α)
    (hl : ∀ a ∈ ls, a ≤ T) (hu : ∀ b ∈ us, T ≤ b) : ∀ a ∈ ls, ∀ b ∈ us, a ≤ b :=
  fun a ha b hb => le_trans (hl a ha) (hu b hb)

end Delta5.N7acc

#print axioms Delta5.N7acc.fkOK_sound
