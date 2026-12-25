import Mathlib
import LRSpectrumFull.Delta5.N7K4.Leaf3

/-!
# Packed.S6A: the real-analysis tail of `leaf_sound` as a lemma over real hypotheses
(copied from `N7K4.Leaf3.leaf_sound`; the two interval-arithmetic inputs `hrow` and `hcapsS` are hypotheses)
-/

open CoveringAtInfinity

namespace Delta5.N7K4

theorem leaf_core (D : ℕ) (hD : 3 ≤ D) (f g : ℕ) (ms : List ℕ) (z : ℕ → ℝ)
    (hz0 : z 0 = 1) (hpos : ∀ k, k ≤ 7 → 0 < z k)
    (hf : f ≤ 7) (hgf : g ≤ f) (hKpos : 0 < kfOf D (f - g))
    (hk1 : f - g ≤ 1 → kfOf D (f - g) = 1 ∧ cOf D (f - g) = 1)
    (hk2 : 2 ≤ f - g → kfOf D (f - g) = D - 2 * (f - g) ∧ cOf D (f - g) = D - 2 ∧ 2 * (f - g) < D)
    (hm0 : lgetN ms 0 < 2)
    (hrow : ∀ i, i ≤ 7 - f → ∀ j, j ≤ 7 - f →
      Rel (Nat.ble 2 (f - g)) (((lgetN ms j : ℝ) + 1 / (D : ℝ)) / z j +
        wsR z (7 - f + 1) (Wl (kfOf D (f - g)) (cOf D (f - g)) g (f - g)) / ((D : ℝ) * (kfOf D (f - g) : ℕ)))
        (((lgetN ms i : ℝ) + 1 - 1 / (D : ℝ)) / z i))
    (hcaps : Caps (1 / (D : ℝ)) (2 * (cOf D (f - g) : ℕ) / ((D : ℝ) * (kfOf D (f - g) : ℕ))) z (Nat.ble 2 (f - g)) (f - g) g (7 - f + 1)) :
    Hit D z := by
  set r := f - g with hr
  set Kf := kfOf D r with hKf
  set c := cOf D r with hc
  set s := 7 - f with hs
  have hD1 : 1 ≤ D := by omega
  have hD' : (3 : ℝ) ≤ D := by exact_mod_cast hD
  have hδ0 : 0 < 1 / (D : ℝ) := by positivity
  have hδ1 : 2 * (1 / (D : ℝ)) < 1 := by
    rw [mul_one_div, div_lt_one (by linarith)]; linarith
  -- extremal indices
  have hne : (Finset.range (s + 1)).Nonempty := ⟨0, by simp⟩
  obtain ⟨ja, hja, hjamax⟩ := Finset.exists_max_image (Finset.range (s + 1))
    (fun j => ((lgetN ms j : ℝ) + 1 / (D : ℝ)) / z j) hne
  obtain ⟨ib, hib, hibmin⟩ := Finset.exists_min_image (Finset.range (s + 1))
    (fun i => ((lgetN ms i : ℝ) + 1 - 1 / (D : ℝ)) / z i) hne
  simp only [Finset.mem_range] at hja hib
  set A := ((lgetN ms ja : ℝ) + 1 / (D : ℝ)) / z ja with hA
  set B := ((lgetN ms ib : ℝ) + 1 - 1 / (D : ℝ)) / z ib with hB
  have hrel := hrow ib (by omega) ja (by omega)
  have hrelNN : Rel (Nat.ble 2 r) (NN (1 / (D : ℝ)) (2 * c / ((D : ℝ) * Kf)) z r g (s + 1)) (B - A) := by
    rw [NN_eq z D Kf c (by omega) hKpos]
    cases hst : Nat.ble 2 r <;> rw [hst] at hrel <;> simp only [Rel, Bool.false_eq_true, if_false, if_true] at hrel ⊢ <;> linarith
  have hKpos' : (0 : ℝ) ≤ 2 * c / ((D : ℝ) * Kf) := by positivity
  have hzpos : ∀ k, s + 1 ≤ k → k < s + 1 + g + r → 0 < z k := fun k h1 h2 => hpos k (by omega)
  have hNN0 := NN_nonneg (1 / (D : ℝ)) (2 * c / ((D : ℝ) * Kf)) z r hδ0.le hKpos' g (s + 1) hzpos
  have hAB : A ≤ B := by
    have := hrelNN.le; linarith
  have hcapsS := hcaps
  have hbase := base_ok z D r Kf c hD (fun h1 => hk1 h1) (fun h2 => hk2 h2)
  obtain ⟨t, htA, htB, htG⟩ := nested (1 / (D : ℝ)) (2 * c / ((D : ℝ) * Kf)) z (Nat.ble 2 r) r hδ0 hδ1 hKpos' hbase g
    (s + 1) A B hzpos hcapsS hAB hrelNN
  have hz0' : 0 < z 0 := hpos 0 (by omega)
  have hm0R : (lgetN ms 0 : ℝ) + 1 ≤ 2 := by exact_mod_cast hm0
  have hAj : ∀ j, j ≤ s → ((lgetN ms j : ℝ) + 1 / (D : ℝ)) ≤ t * z j := by
    intro j hj
    have h1 := hjamax j (Finset.mem_range.2 (by omega))
    simp only at h1
    have hzj : 0 < z j := hpos j (by omega)
    have : ((lgetN ms j : ℝ) + 1 / (D : ℝ)) / z j ≤ t := le_trans h1 htA
    rwa [div_le_iff₀ hzj] at this
  have hBj : ∀ j, j ≤ s → t * z j ≤ (lgetN ms j : ℝ) + 1 - 1 / (D : ℝ) := by
    intro j hj
    have h1 := hibmin j (Finset.mem_range.2 (by omega))
    simp only at h1
    have hzj : 0 < z j := hpos j (by omega)
    have : t ≤ ((lgetN ms j : ℝ) + 1 - 1 / (D : ℝ)) / z j := le_trans htB h1
    rwa [le_div_iff₀ hzj] at this
  refine ⟨t, ⟨lgetN ms 0, hm0, ?_, ?_⟩, ?_⟩
  · have := hAj 0 (by omega); rwa [hz0, mul_one] at this
  · have := hBj 0 (by omega); rwa [hz0, mul_one] at this
  · intro i hi
    by_cases his : i ≤ s
    · exact ⟨lgetN ms i, hAj i his, hBj i his⟩
    · have ht0 : 0 ≤ t := by
        have := hAj 0 (by omega)
        rw [hz0, mul_one] at this
        have : (0 : ℝ) ≤ (lgetN ms 0 : ℝ) := Nat.cast_nonneg _
        linarith
      apply mem_K_of_le_nd (mul_nonneg ht0 (hpos i hi).le)
      exact htG i (by omega) (by omega)

end Delta5.N7K4
