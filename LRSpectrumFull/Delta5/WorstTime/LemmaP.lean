/-
  WorstTime/LemmaP: Lemma P of WOW_3: from the phase statement PHI to a lonely time when all
  runners are fast compared with the slowest one.
-/
import LRSpectrumFull.Delta5.WorstTime.Phase

open LonelyTime

namespace Delta5.WorstTime

theorem lemma_P {D J : ℕ} (hD : 2 ≤ D) {z0 : ℝ} (hz0 : 1 ≤ z0) (NF : ℕ) (zs : ℕ → ℝ)
    (hphi : ∀ X : ℕ → ℝ, (∀ i < NF, 0 ≤ X i ∧ X i ≤ 1) →
      ∃ j : ℕ, 1 ≤ j ∧ j ≤ J ∧ ∃ v : ℝ, 1 / (D : ℝ) ≤ v ∧ v ≤ 1 - 1 / (D : ℝ) ∧
        ∀ i < NF, Good (1 / (D : ℝ)) (j * X i + v * (zs i / z0))) :
    ∃ t : ℝ, 1 / (D : ℝ) ≤ t ∧ t ≤ (J * ((z0 + D - 1) / D) + (1 - 1 / (D : ℝ))) / z0 ∧
      Good (1 / (D : ℝ)) (t * z0) ∧ ∀ i < NF, Good (1 / (D : ℝ)) (t * zs i) := by
  have hD' : (2 : ℝ) ≤ D := by exact_mod_cast hD
  have hD0 : (0 : ℝ) < D := by linarith
  have hz0' : 0 < z0 := by linarith
  set a : ℕ := ⌈(z0 - 1) / D⌉₊ with ha
  have ha1 : (z0 - 1) / D ≤ a := Nat.le_ceil _
  have ha2 : (a : ℝ) < (z0 - 1) / D + 1 := Nat.ceil_lt_add_one (by positivity)
  obtain ⟨j, hj1, hj2, v, hv1, hv2, hg⟩ := hphi (fun i => Int.fract (a * zs i / z0))
    (fun i _ => ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩)
  refine ⟨(j * a + v) / z0, ?_, ?_, ?_, ?_⟩
  · rw [le_div_iff₀ hz0']
    have h1 : (1 : ℝ) ≤ j := by exact_mod_cast hj1
    have h2 : (0 : ℝ) ≤ a := by positivity
    have h3 : (z0 - 1) ≤ a * D := by rwa [div_le_iff₀ hD0] at ha1
    have : 1 / (D : ℝ) * z0 ≤ a + 1 / D := by
      have : 1 / (D : ℝ) * z0 = (z0 - 1) / D + 1 / D := by field_simp; ring
      rw [this]; linarith
    nlinarith
  · rw [div_le_div_iff_of_pos_right hz0']
    have h1 : (j : ℝ) ≤ J := by exact_mod_cast hj2
    have h2 : (0 : ℝ) ≤ a := by positivity
    have h3 : (a : ℝ) ≤ (z0 + D - 1) / D := by
      have : (z0 - 1) / D + 1 = (z0 + D - 1) / D := by field_simp; ring
      linarith
    have h4 : (j : ℝ) * a ≤ J * ((z0 + D - 1) / D) := by
      calc (j : ℝ) * a ≤ J * a := mul_le_mul_of_nonneg_right h1 h2
        _ ≤ J * ((z0 + D - 1) / D) := mul_le_mul_of_nonneg_left h3 (by positivity)
    linarith
  · have e : (j * a + v) / z0 * z0 = j * a + v := div_mul_cancel₀ _ hz0'.ne'
    rw [e]
    exact good_of_icc ((j : ℤ) * a) (by push_cast; linarith) (by push_cast; linarith)
  · intro i hi
    have hgi := hg i hi
    simp only at hgi
    set x : ℝ := a * zs i / z0 with hx
    have hf := Int.floor_add_fract x
    have e : (j * a + v) / z0 * zs i =
        (j * Int.fract x + v * (zs i / z0)) + (((j : ℤ) * ⌊x⌋ : ℤ) : ℝ) := by
      have : (j * a + v) / z0 * zs i = j * x + v * (zs i / z0) := by rw [hx]; field_simp
      rw [this]; push_cast
      linear_combination (-(j : ℝ)) * hf
    rw [e]
    exact good_add_int hgi _

end Delta5.WorstTime
