import LRSpectrumFull.Delta5.Plan.All.Written.LemmaU

/-!
# Written.SlabU: the slab Lemma U (tile F2 of `ZoneFar`), proved from `St 6 L26` and `Land.land_covered`
(WRITTEN, NOT COMPILED.  NO `sorry` in this file.)

Statement: `St 6 L26 → CovOn (11/2 ≤ z_1 ≤ 31/4, 60 z_1 ≤ z_2)`  (the F2 tile of K6_ZONE_PLAN; `Route.lean`'s `SlabU`).

Proof (LEMMAS_REF section 3, "K = 60 on [11/2, 31/4]: COMPLETE in ONE leaf"; re-derived here):
`r = z_1/z_2 ≤ 1/60`, `N = ⌈(5/9)/r⌉`, `u = N r ∈ [5/9, 5/9 + r]`.  For `j = 2..6` and `τ ∈ [1/9, 8/9]` the position
`y = j u + τ r` lies in `[L_j + 1/9, L_j + 8/9]` with `L = (1, 1, 2, 2, 3)`: lower ends `10/9, 15/9, 20/9, 25/9, 30/9`
and upper ends `5j/9 + (j + 8/9)/60 = 1.159, 1.731, 2.304, 2.876, 3.448` (tightest: `j = 5`, slack `0.0126`).
Clock, round 0: `y ≥ L + 1/9 ≥ 10/9 ≥ z_1/9` since `z_1 ≤ 31/4 < 10`, and `y ≤ L + 8/9 ≤ 35/9 ≤ 8 z_1/9` since `z_1 ≥ 11/2 > 35/8`.
-/

open CoveringAtInfinity

namespace Delta5.Written

/-- tile F2 -/
def SlabU : Prop :=
  Delta5.K7.St 6 Delta5.K7.L26 →
    Delta5.K7.CovOn (fun w => 11 / 2 ≤ w 0 ∧ w 0 ≤ 31 / 4 ∧ 60 * w 0 ≤ w 1)

/-- the window arithmetic of one entry, abstract in `j L`; the numeric side conditions are discharged per `j`. -/
lemma slab_entry (j L u r τ : ℝ) (hj0 : 0 ≤ j) (hr0 : 0 ≤ r) (hr : r ≤ 1 / 60)
    (hu1 : 5 / 9 ≤ u) (hu2 : u ≤ 5 / 9 + r) (ht1 : 1 / 9 ≤ τ) (ht2 : τ ≤ 8 / 9)
    (hlo : L + 1 / 9 ≤ 5 * j / 9) (hhi : 5 * j / 9 + (j + 8 / 9) / 60 ≤ L + 8 / 9) :
    L + 1 / 9 ≤ j * u + τ * r ∧ j * u + τ * r ≤ L + 8 / 9 := by
  have A := mul_le_mul_of_nonneg_left hu1 hj0
  have A2 := mul_le_mul_of_nonneg_left hu2 hj0
  have B := mul_le_mul_of_nonneg_left hr hj0
  have C := mul_le_mul_of_nonneg_right ht1 hr0
  have C2 := mul_le_mul_of_nonneg_right ht2 hr0
  constructor
  · nlinarith [A, C]
  · nlinarith [A2, B, C2]

theorem slabU_proof : SlabU := by
  intro hSt w hm hw hR
  obtain ⟨ha, ha2, hb⟩ := hR
  have hw0 : 0 < w 0 := by linarith
  have hw1 : 0 < w 1 := by linarith
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = w 0 / w 1 := ⟨_, rfl⟩
  have hr0 : 0 < r := by rw [hr]; exact div_pos hw0 hw1
  have hr60 : r ≤ 1 / 60 := by
    rw [hr, div_le_iff₀ hw1]; linarith
  obtain ⟨hu1, hu2⟩ := lap_bounds (show (0 : ℝ) ≤ 5 / 9 by norm_num) hr0
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = ⌈(5 / 9 : ℝ) / r⌉₊ := ⟨_, rfl⟩
  rw [← hN] at hu1 hu2
  have key : ∀ e ∈ Delta5.K7.L26, ∃ (L : ℤ) (k : ℕ), k < 2 ∧ ∀ τ : ℝ, (e.2 : ℝ) + 1 / 9 ≤ τ →
      τ ≤ (e.2 : ℝ) + 8 / 9 →
      ((L : ℝ) + 1 / 9 ≤ (e.1 : ℝ) * ((N : ℝ) * r) + τ * r ∧
        (e.1 : ℝ) * ((N : ℝ) * r) + τ * r ≤ (L : ℝ) + 8 / 9) ∧
      ((k : ℝ) + 1 / 9) * w 0 ≤ (e.1 : ℝ) * ((N : ℝ) * r) + τ * r ∧
      (e.1 : ℝ) * ((N : ℝ) * r) + τ * r ≤ ((k : ℝ) + 8 / 9) * w 0 := by
    intro e he
    obtain ⟨hj2, hj6, hκ⟩ := mem_L26 e he
    have hκ' : (e.2 : ℝ) = 0 := by rw [hκ]; simp
    -- the arc of entry j
    obtain ⟨L, hL1, hL3, hlo, hhi⟩ : ∃ L : ℤ, 1 ≤ L ∧ L ≤ 3 ∧
        (L : ℝ) + 1 / 9 ≤ 5 * (e.1 : ℝ) / 9 ∧ 5 * (e.1 : ℝ) / 9 + ((e.1 : ℝ) + 8 / 9) / 60 ≤ (L : ℝ) + 8 / 9 := by
      have : e.1 = 2 ∨ e.1 = 3 ∨ e.1 = 4 ∨ e.1 = 5 ∨ e.1 = 6 := by omega
      rcases this with h | h | h | h | h <;> rw [h]
      · exact ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
      · exact ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
      · exact ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
      · exact ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
      · exact ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
    refine ⟨L, 0, by norm_num, fun τ h1 h2 => ?_⟩
    rw [hκ'] at h1 h2
    have win := slab_entry (e.1 : ℝ) (L : ℝ) ((N : ℝ) * r) r τ (Nat.cast_nonneg _) hr0.le hr60 hu1 hu2
      (by linarith) (by linarith) hlo hhi
    have hL1' : (1 : ℝ) ≤ L := by exact_mod_cast hL1
    have hL3' : (L : ℝ) ≤ 3 := by exact_mod_cast hL3
    push_cast
    refine ⟨⟨win.1, win.2⟩, ?_, ?_⟩
    · nlinarith [win.1]
    · nlinarith [win.2]
  subst hr
  exact land_covered Delta5.K7.L26 hSt w hm hw N key

end Delta5.Written

#print axioms Delta5.Written.slabU_proof
