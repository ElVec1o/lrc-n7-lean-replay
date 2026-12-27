import LRSpectrumFull.Delta5.N7.P3.Defs

/-!
# N7.P3.Ulow: a ULOW column box for ANY list of the plan (LEAN_P3, 2026-12-27; WRITTEN, NOT COMPILED)

`Delta5.Written.cell_core` handles only the lists `{2..6} × {κ}`.  The plan A columns use `L26`, `L26r`, `F12356`, `F12356r`
and `P12345r`, so this file repeats the proof of `cell_core` for an arbitrary list `l` with `St 6 l` and the hypothesis
`∀ e ∈ l, entryB a0 a1 x0 (a1/C) e.1 e.2 = true` (`entryB` and `entryB_sound` are the compiled ones of `Written.ULow`).
A ULOW box is `z_1 ∈ [a0, a1]`, `z_2 ≥ C` (with `C ≤ 320`): the ray `r = z_1/z_2 ∈ (0, a1/C]`, lap `N = ⌈x0/r⌉`.
-/

open CoveringAtInfinity

namespace Delta5.P3
open Delta5.Written

structure UlowCell where
  a0 : ℚ
  a1 : ℚ
  C : ℚ
  x0 : ℚ
  list : ListId

def ulowB (c : UlowCell) : Bool :=
  decide (0 < c.C ∧ c.C ≤ 320 ∧ 0 ≤ c.x0 ∧ 0 ≤ c.a0) &&
    (listOf c.list).all fun e => entryB c.a0 c.a1 c.x0 (c.a1 / c.C) e.1 e.2

/-- core of a ULOW box for an arbitrary list (the proof of `Written.cell_core`, with the per-entry hypothesis) -/
theorem ulow_core (a0 a1 C x0 : ℚ) (l : List (ℕ × ℤ)) (hSt : Delta5.K7.St 6 l)
    (hok : ∀ e ∈ l, entryB a0 a1 x0 (a1 / C) e.1 e.2 = true)
    (hC : 0 < C) (hx : 0 ≤ x0) (w : Fin 7 → ℝ) (hm : Monotone w) (hw : ∀ i, 1 ≤ w i)
    (h0 : (a0 : ℝ) ≤ w 0) (h1 : w 0 ≤ a1) (h2 : (C : ℝ) ≤ w 1) : Covered 2 (delta 7) w := by
  have hw0 : 0 < w 0 := lt_of_lt_of_le one_pos (hw 0)
  have hw1 : 0 < w 1 := lt_of_lt_of_le one_pos (hw 1)
  have hCr : (0 : ℝ) < C := by exact_mod_cast hC
  have hCne : (C : ℝ) ≠ 0 := hCr.ne'
  have ha1 : (0 : ℝ) ≤ a1 := by linarith
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = w 0 / w 1 := ⟨_, rfl⟩
  have hr0 : 0 < r := by rw [hr]; exact div_pos hw0 hw1
  have hrρ : r ≤ ((a1 / C : ℚ) : ℝ) := by
    push_cast
    rw [hr, div_le_iff₀ hw1]
    have e : (a1 : ℝ) / C * C = a1 := by field_simp
    have := mul_le_mul_of_nonneg_left h2 (div_nonneg ha1 hCr.le)
    linarith
  have hx0 : (0 : ℝ) ≤ (x0 : ℝ) := by exact_mod_cast hx
  obtain ⟨hu1, hu2⟩ := lap_bounds hx0 hr0
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = ⌈(x0 : ℝ) / r⌉₊ := ⟨_, rfl⟩
  rw [← hN] at hu1 hu2
  have key : ∀ e ∈ l, ∃ (L : ℤ) (k : ℕ), k < 2 ∧ ∀ τ : ℝ, (e.2 : ℝ) + 1 / 9 ≤ τ →
      τ ≤ (e.2 : ℝ) + 8 / 9 →
      ((L : ℝ) + 1 / 9 ≤ (e.1 : ℝ) * ((N : ℝ) * r) + τ * r ∧
        (e.1 : ℝ) * ((N : ℝ) * r) + τ * r ≤ (L : ℝ) + 8 / 9) ∧
      ((k : ℝ) + 1 / 9) * w 0 ≤ (e.1 : ℝ) * ((N : ℝ) * r) + τ * r ∧
      (e.1 : ℝ) * ((N : ℝ) * r) + τ * r ≤ ((k : ℝ) + 8 / 9) * w 0 := by
    intro e he
    obtain ⟨L, k, hk, hall⟩ := entryB_sound a0 a1 x0 (a1 / C) e.1 e.2 (hok e he)
    refine ⟨L, k, hk, fun τ t1 t2 => ?_⟩
    exact hall (w 0) r ((N : ℝ) * r) τ h0 h1 hr0.le hrρ hu1 hu2 t1 t2
  subst hr
  exact land_covered l hSt w hm hw N key

/-- soundness of a ULOW box: `ulowB c = true`, `St 6` of its list, `w` with `z_1 ∈ [a0, a1]`, `z_2 ≥ C` -/
theorem ulow_cell_covered (c : UlowCell) (hc : ulowB c = true) (hSt : Delta5.K7.St 6 (listOf c.list))
    (w : Fin 7 → ℝ) (hm : Monotone w) (hw : ∀ i, 1 ≤ w i)
    (h0 : (c.a0 : ℝ) ≤ w 0) (h1 : w 0 ≤ c.a1) (h2 : (c.C : ℝ) ≤ w 1) : Covered 2 (delta 7) w := by
  unfold ulowB at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hc
  obtain ⟨⟨hC, -, hx, -⟩, hall⟩ := hc
  exact ulow_core c.a0 c.a1 c.C c.x0 (listOf c.list) hSt (fun e he => hall e he) hC hx w hm hw h0 h1 h2

end Delta5.P3
