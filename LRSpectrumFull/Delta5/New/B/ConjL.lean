/-
  Delta5/New/B/ConjL: the conditional implication (L-c) item 1 of ROUND7/WOW_C/PROOFS.md.

  Conjecture L (time-level law): `T_d(δ) ≤ C / (1/δ - d - 1)` for all `d` and `0 < δ ≤ 1/(d+2)`,
  stated here in the "upper bound" form (every `z ∈ [1,∞)^d` has a lonely time in
  `[0, C/(1/δ - d - 1)]`).  We prove: Conjecture L with constant `C` implies
  `riffordN d ≤ ⌊C⌋ + 1` for every `d`.  The bridge `covered_of_lonely` (a lonely time in
  `[0, C]` gives covering in `⌊C⌋ + 1` rounds) is unconditional.
-/
import LRSpectrumFull.CoveringAtInfinity
import LRSpectrumFull.Delta5.New.B.Basic

open CoveringAtInfinity (Covered riffordN delta delta_pos mem_K_of_le_nd le_nd_of_mem_K K KRounds admissible)

namespace Delta5.NewB

lemma nd_eq_cai (x : ℝ) : CoveringAtInfinity.nd x = nd x := rfl

/-- A lonely time in `[0, C]` gives covering in `⌊C⌋₊ + 1` rounds. -/
theorem covered_of_lonely {d : ℕ} {δ C t : ℝ} (hδ : 0 ≤ δ) {z : Fin d → ℝ} (hz : ∀ i, 1 ≤ z i)
    (h0 : 0 ≤ t) (htC : t ≤ C) (h : LonelyAt δ z t) : Covered (⌊C⌋₊ + 1) δ z := by
  refine ⟨t, ?_, fun i => mem_K_of_le_nd (by nlinarith [hz i]) (h.2 i)⟩
  obtain ⟨k, hk1, hk2⟩ := mem_K_of_le_nd h0 h.1
  refine ⟨k, ?_, hk1, hk2⟩
  have : (k : ℝ) ≤ C := by linarith
  have : k ≤ ⌊C⌋₊ := Nat.le_floor this
  omega

/-- Conjecture L with constant `C`. -/
def ConjL (C : ℝ) : Prop :=
  ∀ (d : ℕ) (δ : ℝ), 0 < δ → δ ≤ 1 / ((d : ℝ) + 2) →
    ∀ z : Fin d → ℝ, (∀ i, 1 ≤ z i) →
      ∃ t, 0 ≤ t ∧ t ≤ C / (1 / δ - d - 1) ∧ LonelyAt δ z t

/-- The level-`δ_d` instance of Conjecture L: a uniform time bound `C` gives `N_d ≤ ⌊C⌋ + 1`. -/
theorem riffordN_le_of_timeBound {d : ℕ} {C : ℝ}
    (h : ∀ z : Fin d → ℝ, (∀ i, 1 ≤ z i) → ∃ t, 0 ≤ t ∧ t ≤ C ∧ LonelyAt (delta d) z t) :
    riffordN d ≤ ((⌊C⌋₊ + 1 : ℕ) : ℕ∞) := by
  apply sInf_le
  refine ⟨⌊C⌋₊ + 1, ⟨by omega, fun z hz => ?_⟩, rfl⟩
  obtain ⟨t, h0, htC, hl⟩ := h z hz
  exact covered_of_lonely (delta_pos d).le hz h0 htC hl

/-- **(L-c) 1.** Conjecture L with constant `C` implies `N_d ≤ ⌊C⌋ + 1` for every `d`. -/
theorem riffordN_le_of_conjL {C : ℝ} (hL : ConjL C) (d : ℕ) :
    riffordN d ≤ ((⌊C⌋₊ + 1 : ℕ) : ℕ∞) := by
  apply riffordN_le_of_timeBound
  intro z hz
  have hd : (0 : ℝ) < (d : ℝ) + 2 := by positivity
  obtain ⟨t, h0, ht, hl⟩ := hL d (delta d) (delta_pos d) le_rfl z hz
  have e : C / (1 / delta d - d - 1) = C := by
    unfold delta
    rw [one_div_one_div, show (d : ℝ) + 2 - d - 1 = 1 by ring, div_one]
  exact ⟨t, h0, by rw [e] at ht; exact ht, hl⟩

end Delta5.NewB
