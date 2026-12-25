import LRSpectrumFull.CoveringAtInfinity

/-!
# N7K4.Nested: Lemma A (interval) and the nested free-top induction

`Gd δ x` : the distance of `x` to the nearest integer is at least `δ` (`nd x = |x - round x|`).
* `lemA`   : a closed interval of length `≥ 2δ` contains a closed good subinterval of length
             `≥ min ((len - 2δ)/2) (1 - 2δ)`  (Lemma A of SHRINK_FABLE sec. 1).
* `nested` : the induction over the nested free runners `z k0, ..., z (k0+g-1)` (weights `2δ·2^(t-1)`, caps),
             ending in a base hypothesis for the `r` measure runners.
No measure theory in this file.
-/

open CoveringAtInfinity

namespace Delta5.N7K4

/-- good at level `δ`: at distance at least `δ` from every integer. -/
def Gd (δ x : ℝ) : Prop := δ ≤ nd x

theorem gd_of_gap {δ x : ℝ} {k : ℤ} (h1 : (k : ℝ) + δ ≤ x) (h2 : x ≤ (k : ℝ) + 1 - δ) : Gd δ x := by
  unfold Gd nd
  have key : ∀ j : ℤ, δ ≤ |x - j| := by
    intro j
    rcases le_or_gt j k with hj | hj
    · have : (j : ℝ) ≤ k := by exact_mod_cast hj
      exact le_abs.2 (Or.inl (by linarith))
    · have hj' : k + 1 ≤ j := Int.add_one_le_iff.mpr hj
      have : (k : ℝ) + 1 ≤ j := by exact_mod_cast hj'
      exact le_abs.2 (Or.inr (by linarith))
  exact key (round x)

theorem lemA {δ α β : ℝ} (hδ0 : 0 < δ) (hδ1 : 2 * δ < 1) (h : 2 * δ ≤ β - α) :
    ∃ α' β', α ≤ α' ∧ α' ≤ β' ∧ β' ≤ β ∧ min ((β - α - 2 * δ) / 2) (1 - 2 * δ) ≤ β' - α' ∧
      ∀ x, α' ≤ x → x ≤ β' → Gd δ x := by
  set m : ℤ := ⌊α - δ⌋ + 1 with hm
  have h1 : (m : ℝ) - 1 ≤ α - δ := by
    have := Int.floor_le (α - δ); rw [hm]; push_cast; linarith
  have h2 : α - δ < (m : ℝ) := by
    have := Int.lt_floor_add_one (α - δ); rw [hm]; push_cast; linarith
  have gap0 : ∀ x, α ≤ x → x ≤ (m : ℝ) - δ → Gd δ x := fun x hx hx' =>
    gd_of_gap (k := m - 1) (by push_cast; linarith) (by push_cast; linarith)
  have gap1 : ∀ x, (m : ℝ) + δ ≤ x → x ≤ (m : ℝ) + 1 - δ → Gd δ x := fun x hx hx' =>
    gd_of_gap (k := m) hx hx'
  have hminl : min ((β - α - 2 * δ) / 2) (1 - 2 * δ) ≤ (β - α - 2 * δ) / 2 := min_le_left _ _
  have hminr : min ((β - α - 2 * δ) / 2) (1 - 2 * δ) ≤ 1 - 2 * δ := min_le_right _ _
  by_cases ha : β ≤ (m : ℝ) - δ
  · exact ⟨α, β, le_refl _, by linarith, le_refl _, by linarith, fun x hx hx' => gap0 x hx (by linarith)⟩
  · rw [not_le] at ha
    by_cases hb : (m : ℝ) + 1 - δ ≤ β
    · exact ⟨(m : ℝ) + δ, (m : ℝ) + 1 - δ, by linarith, by linarith, hb, by linarith, gap1⟩
    · rw [not_le] at hb
      by_cases hc : (β - (m : ℝ) - δ) ≤ ((m : ℝ) - δ - α)
      · exact ⟨α, (m : ℝ) - δ, le_refl _, by linarith, by linarith, by linarith,
          fun x hx hx' => gap0 x hx hx'⟩
      · rw [not_le] at hc
        exact ⟨(m : ℝ) + δ, β, by linarith, by linarith, le_refl _, by linarith,
          fun x hx hx' => gap1 x hx (by linarith)⟩

theorem lemA_t {δ v a b : ℝ} (hδ0 : 0 < δ) (hδ1 : 2 * δ < 1) (hv : 0 < v) (h : 2 * δ / v ≤ b - a) :
    ∃ a' b', a ≤ a' ∧ a' ≤ b' ∧ b' ≤ b ∧
      min ((b - a - 2 * δ / v) / 2) ((1 - 2 * δ) / v) ≤ b' - a' ∧ ∀ t, a' ≤ t → t ≤ b' → Gd δ (t * v) := by
  have h' : 2 * δ ≤ b * v - a * v := by
    have := mul_le_mul_of_nonneg_right h hv.le
    rw [div_mul_cancel₀ _ hv.ne'] at this; linarith
  obtain ⟨α', β', h1, h2, h3, h4, h5⟩ := lemA hδ0 hδ1 h'
  refine ⟨α' / v, β' / v, ?_, ?_, ?_, ?_, ?_⟩
  · rw [le_div_iff₀ hv]; exact h1
  · exact div_le_div_of_nonneg_right h2 hv.le
  · rw [div_le_iff₀ hv]; exact h3
  · have e1 : (b - a - 2 * δ / v) / 2 = ((b * v - a * v - 2 * δ) / 2) / v := by field_simp
    rw [e1, min_div_div_right hv.le]
    have : min ((b * v - a * v - 2 * δ) / 2) (1 - 2 * δ) / v ≤ (β' - α') / v :=
      div_le_div_of_nonneg_right h4 hv.le
    rwa [sub_div β' α' v] at this
  · intro t ht1 ht2
    apply h5
    · rw [div_le_iff₀ hv] at ht1; linarith
    · rw [le_div_iff₀ hv] at ht2; linarith

/-! ## relation helper: strict or non-strict -/

def Rel (st : Bool) (x y : ℝ) : Prop := if st = true then x < y else x ≤ y

theorem Rel.le {st : Bool} {x y : ℝ} (h : Rel st x y) : x ≤ y := by
  cases st <;> simp [Rel] at h <;> linarith

theorem Rel.mono {st : Bool} {x y y' : ℝ} (h : Rel st x y) (hy : y ≤ y') : Rel st x y' := by
  cases st <;> simp [Rel] at h ⊢ <;> linarith

theorem Rel.min {st : Bool} {x a b : ℝ} (ha : Rel st x a) (hb : Rel st x b) : Rel st x (min a b) := by
  rcases le_total a b with h | h
  · rw [min_eq_left h]; exact ha
  · rw [min_eq_right h]; exact hb

theorem Rel.half {st : Bool} {x y c : ℝ} (h : Rel st (c + 2 * x) y) : Rel st x ((y - c) / 2) := by
  cases st <;> simp [Rel] at h ⊢ <;> linarith

/-! ## the nested sums and caps -/

noncomputable def sumInv (z : ℕ → ℝ) (k0 r : ℕ) : ℝ := ∑ t ∈ Finset.range r, 1 / z (k0 + t)

/-- `NN g k0` : the required window length for `g` nested runners `z k0 ..` followed by `r` measure runners. -/
noncomputable def NN (δ cR : ℝ) (z : ℕ → ℝ) (r : ℕ) : ℕ → ℕ → ℝ
  | 0, k0 => cR * sumInv z k0 r
  | g + 1, k0 => 2 * δ / z k0 + 2 * NN δ cR z r g (k0 + 1)

def Caps (δ cR : ℝ) (z : ℕ → ℝ) (st : Bool) (r : ℕ) : ℕ → ℕ → Prop
  | 0, _ => True
  | g + 1, k0 => Rel st (NN δ cR z r g (k0 + 1)) ((1 - 2 * δ) / z k0) ∧ Caps δ cR z st r g (k0 + 1)

theorem sumInv_nonneg (z : ℕ → ℝ) (k0 r : ℕ) (hz : ∀ k, k0 ≤ k → k < k0 + r → 0 < z k) : 0 ≤ sumInv z k0 r := by
  unfold sumInv
  apply Finset.sum_nonneg
  intro t ht
  have := hz (k0 + t) (by omega) (by have := Finset.mem_range.mp ht; omega)
  positivity

theorem NN_nonneg (δ cR : ℝ) (z : ℕ → ℝ) (r : ℕ) (hδ : 0 ≤ δ) (hc : 0 ≤ cR) :
    ∀ g k0, (∀ k, k0 ≤ k → k < k0 + g + r → 0 < z k) → 0 ≤ NN δ cR z r g k0 := by
  intro g
  induction g with
  | zero =>
    intro k0 hz
    simp only [NN]
    exact mul_nonneg hc (sumInv_nonneg z k0 r (fun k h1 h2 => hz k h1 (by omega)))
  | succ g ih =>
    intro k0 hz
    simp only [NN]
    have h0 : 0 < z k0 := hz k0 le_rfl (by omega)
    have := ih (k0 + 1) (fun k h1 h2 => hz k (by omega) (by omega))
    have : 0 ≤ 2 * δ / z k0 := by positivity
    linarith

theorem nested (δ cR : ℝ) (z : ℕ → ℝ) (st : Bool) (r : ℕ) (hδ0 : 0 < δ) (hδ1 : 2 * δ < 1) (hc : 0 ≤ cR)
    (hbase : ∀ k0 A B, (∀ k, k0 ≤ k → k < k0 + r → 0 < z k) → A ≤ B → Rel st (NN δ cR z r 0 k0) (B - A) →
      ∃ t, A ≤ t ∧ t ≤ B ∧ ∀ k, k0 ≤ k → k < k0 + r → Gd δ (t * z k)) :
    ∀ g k0 A B, (∀ k, k0 ≤ k → k < k0 + g + r → 0 < z k) → Caps δ cR z st r g k0 → A ≤ B →
      Rel st (NN δ cR z r g k0) (B - A) →
      ∃ t, A ≤ t ∧ t ≤ B ∧ ∀ k, k0 ≤ k → k < k0 + g + r → Gd δ (t * z k) := by
  intro g
  induction g with
  | zero =>
    intro k0 A B hz _ hAB hrel
    obtain ⟨t, h1, h2, h3⟩ := hbase k0 A B (fun k a b => hz k a (by omega)) hAB hrel
    exact ⟨t, h1, h2, fun k a b => h3 k a (by omega)⟩
  | succ g ih =>
    intro k0 A B hz hcaps hAB hrel
    have h0 : 0 < z k0 := hz k0 le_rfl (by omega)
    have hnn := NN_nonneg δ cR z r hδ0.le hc g (k0 + 1) (fun k h1 h2 => hz k (by omega) (by omega))
    simp only [NN] at hrel
    have hlen : 2 * δ / z k0 ≤ B - A := by
      have := hrel.le; linarith
    obtain ⟨a', b', ha1, ha2, hb1, hlen', hgood⟩ := lemA_t hδ0 hδ1 h0 hlen
    obtain ⟨hcap, hcaps'⟩ := hcaps
    have hr1 : Rel st (NN δ cR z r g (k0 + 1)) ((B - A - 2 * δ / z k0) / 2) := Rel.half hrel
    have hr2 : Rel st (NN δ cR z r g (k0 + 1)) (b' - a') :=
      (Rel.min hr1 hcap).mono hlen'
    obtain ⟨t, ht1, ht2, ht3⟩ := ih (k0 + 1) a' b' (fun k h1 h2 => hz k (by omega) (by omega)) hcaps' ha2 hr2
    refine ⟨t, by linarith, by linarith, ?_⟩
    intro k hk1 hk2
    rcases Nat.eq_or_lt_of_le hk1 with h | h
    · subst h; exact hgood t ht1 ht2
    · exact ht3 k (by omega) (by omega)

end Delta5.N7K4
