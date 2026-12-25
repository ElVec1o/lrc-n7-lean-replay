import LRSpectrumFull.CoveringEffective

/-!
# Plan.All.Final: `riffordN 7 = 2` from four case statements

Design skeleton (LEAN_PLAN_ALL, 2026-12-24). Stand-alone: imports only `CoveringEffective` (lower bound
`two_le_riffordN`). The four case statements are `Prop`s; the assembly and the exhaustiveness of the
split are PROVED here (no sorry). Discharging:
* `CaseLe4`  : exactly the type of `Delta5.N7K4.K4_final` (dev tree), so `fun z hz h => K4_final z hz h`.
* `CaseK 5`, `CaseK 6`, `CaseK 7` : open; each is reduced to its sorted form by `caseK_of_sorted`.
K = number of speeds `≥ 8`.
-/

open CoveringAtInfinity

namespace Delta5.Plan.All

/-- the fast speeds: those `≥ 8` -/
noncomputable def big (z : Fin 7 → ℝ) : Finset (Fin 7) :=
  Finset.univ.filter (fun i => 8 ≤ z i)

/-- K ≤ 4, in the form of `Delta5.N7K4.K4_final` -/
def CaseLe4 : Prop :=
  ∀ z : Fin 7 → ℝ, (∀ i, 1 ≤ z i) →
    (∀ S : Finset (Fin 7), 5 ≤ S.card → ∃ i ∈ S, z i < 8) → Covered 2 (delta 7) z

/-- exactly `k` speeds `≥ 8` -/
def CaseK (k : ℕ) : Prop :=
  ∀ z : Fin 7 → ℝ, (∀ i, 1 ≤ z i) → (big z).card = k → Covered 2 (delta 7) z

/-- sorted form: what each K-module proves -/
def CaseKs (k : ℕ) : Prop :=
  ∀ w : Fin 7 → ℝ, Monotone w → (∀ i, 1 ≤ w i) → (big w).card = k → Covered 2 (delta 7) w

theorem card_big_le (z : Fin 7 → ℝ) : (big z).card ≤ 7 := by
  simpa using Finset.card_le_univ (big z)

/-- the split is exhaustive -/
theorem split_exhaustive (z : Fin 7 → ℝ) :
    (big z).card ≤ 4 ∨ (big z).card = 5 ∨ (big z).card = 6 ∨ (big z).card = 7 := by
  have := card_big_le z; omega

/-- K ≤ 4 gives the `K4_final` side condition -/
theorem four_of_card (z : Fin 7 → ℝ) (h : (big z).card ≤ 4) :
    ∀ S : Finset (Fin 7), 5 ≤ S.card → ∃ i ∈ S, z i < 8 := by
  intro S hS
  by_contra hne
  push Not at hne
  have hsub : S ⊆ big z := fun i hi => by simp [big, hne i hi]
  have := Finset.card_le_card hsub
  omega

/-- covering is invariant under permuting the speeds -/
theorem covered_perm (z : Fin 7 → ℝ) (σ : Equiv.Perm (Fin 7)) (h : Covered 2 (delta 7) (z ∘ σ)) :
    Covered 2 (delta 7) z := by
  obtain ⟨t, ht, hall⟩ := h
  refine ⟨t, ht, fun i => ?_⟩
  have := hall (σ.symm i)
  simpa using this

theorem card_big_perm (z : Fin 7 → ℝ) (σ : Equiv.Perm (Fin 7)) : (big (z ∘ σ)).card = (big z).card := by
  unfold big
  rw [← Finset.card_map σ.toEmbedding]
  congr 1
  ext i
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Function.comp,
    Equiv.toEmbedding_apply]
  constructor
  · rintro ⟨j, hj, rfl⟩; exact hj
  · intro hi; exact ⟨σ.symm i, by simpa using hi, by simp⟩

/-- sorting: each K-module may assume sorted speeds -/
theorem caseK_of_sorted (k : ℕ) (h : CaseKs k) : CaseK k := by
  intro z hz hk
  apply covered_perm z (Tuple.sort z)
  exact h _ (Tuple.monotone_sort z) (fun i => hz _) (by rw [card_big_perm]; exact hk)

/-- 2 rounds are admissible -/
theorem admissible_two (h4 : CaseLe4) (h5 : CaseK 5) (h6 : CaseK 6) (h7 : CaseK 7) : 2 ∈ admissible 7 := by
  refine ⟨by norm_num, fun z hz => ?_⟩
  rcases split_exhaustive z with h | h | h | h
  · exact h4 z hz (four_of_card z h)
  · exact h5 z hz h
  · exact h6 z hz h
  · exact h7 z hz h

/-- **Target.** `N_7 = 2`. -/
theorem riffordN_seven_eq_two (h4 : CaseLe4) (h5 : CaseKs 5) (h6 : CaseKs 6) (h7 : CaseKs 7) :
    riffordN 7 = 2 := by
  apply le_antisymm
  · have hA := admissible_two h4 (caseK_of_sorted 5 h5) (caseK_of_sorted 6 h6) (caseK_of_sorted 7 h7)
    exact sInf_le ⟨2, hA, rfl⟩
  · exact two_le_riffordN 7 (by norm_num) (by norm_num)

end Delta5.Plan.All

#print axioms Delta5.Plan.All.riffordN_seven_eq_two
