import LRSpectrumFull.Delta5.K7.Tiles

/-!
# N7.AccOverlap: task group A (tile overlap), FABLE_N7 LEAN_TASKS section A

`s7Coverage` has no `K` hypothesis, so once `St7R S7` is available the K = 5 and K = 6 cases owe only
the region `z_1 < 11/2` (and, for K = 6, the far zone `z_2 > (59/5) z_1`).
No sorry, no axiom, no native_decide.  Written 2026-12-26 (Sonnet 5.5).
-/

open CoveringAtInfinity

namespace Delta5.N7acc
open Delta5.Plan.All

/-- sorted reading of K: if exactly `k` speeds are `≥ 8` then `w i < 8` whenever `i + k < 7`. -/
lemma lt_eight_of_card_big (w : Fin 7 → ℝ) (hm : Monotone w) (k : ℕ) (hk : (big w).card = k)
    (i : Fin 7) (hi : (i : ℕ) + k < 7) : w i < 8 := by
  by_contra h
  push_neg at h
  have hsub : Finset.Ici i ⊆ big w := by
    intro j hj
    have hij : i ≤ j := Finset.mem_Ici.1 hj
    simp only [big, Finset.mem_filter, Finset.mem_univ, true_and]
    exact le_trans h (hm hij)
  have hc := Finset.card_le_card hsub
  rw [Fin.card_Ici, hk] at hc
  omega

/-- K = 5 above `11/2` needs no certificate of its own. -/
theorem caseKs5_of_low (h7 : Delta5.K7.St7R Delta5.K7.S7)
    (hlow : Delta5.K7.CovOn (fun w => w 0 < 11 / 2 ∧ (big w).card = 5)) : CaseKs 5 := by
  intro w hm hw1 hk
  rcases lt_or_ge (w 0) (11 / 2) with h | h
  · exact hlow w hm hw1 ⟨h, hk⟩
  · have h1 : w 1 < 8 := lt_eight_of_card_big w hm 5 hk 1 (by simp)
    exact Delta5.K7.s7Coverage h7 w hm hw1 ⟨h, by linarith⟩

/-- K = 6: only `z_1 < 11/2` and the far zone `z_2 > (59/5) z_1` are owed. -/
theorem caseKs6_of_low_far (h7 : Delta5.K7.St7R Delta5.K7.S7)
    (hlow : Delta5.K7.CovOn (fun w => w 0 < 11 / 2 ∧ (big w).card = 6))
    (hfar : Delta5.K7.CovOn (fun w => 11 / 2 ≤ w 0 ∧ w 0 < 8 ∧ 59 / 5 * w 0 < w 1)) : CaseKs 6 := by
  intro w hm hw1 hk
  rcases lt_or_ge (w 0) (11 / 2) with h | h
  · exact hlow w hm hw1 ⟨h, hk⟩
  · rcases le_or_gt (w 1) (59 / 5 * w 0) with h2 | h2
    · exact Delta5.K7.s7Coverage h7 w hm hw1 ⟨h, h2⟩
    · have h0 : w 0 < 8 := lt_eight_of_card_big w hm 6 hk 0 (by simp)
      exact hfar w hm hw1 ⟨h, h0, h2⟩

end Delta5.N7acc

#print axioms Delta5.N7acc.caseKs5_of_low
#print axioms Delta5.N7acc.caseKs6_of_low_far
