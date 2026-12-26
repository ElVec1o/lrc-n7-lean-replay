import LRSpectrumFull.Delta5.Plan.All.Written.L22.Align

/-!
# Written.L22.Cover: Theorem L for the list `L22` (WRITTEN, NOT COMPILED)

(LEAN_L22, Sonnet 5.5, 2026-12-26.  NO `sorry`, NO `native_decide`.)

`zoneL22 : St 6 L22 → CovOn (11/2 ≤ w 0 ≤ 10, (128/11) w 0 ≤ w 1)`.  Proof: PROOFS.md section 2 (Theorem L, items (i)-(v)).
Clock lemma: the lap `L ∈ {1..4}` gives position `y ∈ [10/9, 44/9]`, and `(1/9) w0 ≤ 10/9`, `44/9 ≤ (8/9) w0` iff `w0 ≤ 10`, `w0 ≥ 11/2`
(the `k = 0` round of `land_covered`).
-/

open CoveringAtInfinity

namespace Delta5.Written

/-- clock lemma (round 0): `11/2 ≤ a ≤ 10`, `1 ≤ L ≤ 4`, `y ∈ [L + 1/9, L + 8/9]` give `(1/9) a ≤ y ≤ (8/9) a`.
(Equivalently `t = y / a ∈ [1/9, 8/9]` and `t ≥ 10 / (9 a)`.) -/
lemma clock_L22 {a y : ℝ} {L : ℕ} (ha1 : 11 / 2 ≤ a) (ha2 : a ≤ 10) (hL1 : 1 ≤ L) (hL4 : L ≤ 4)
    (y1 : (L : ℝ) + 1 / 9 ≤ y) (y2 : y ≤ (L : ℝ) + 8 / 9) :
    (((0 : ℕ) : ℝ) + 1 / 9) * a ≤ y ∧ y ≤ (((0 : ℕ) : ℝ) + 8 / 9) * a := by
  have hL1' : (1 : ℝ) ≤ L := by exact_mod_cast hL1
  have hL4' : (L : ℝ) ≤ 4 := by exact_mod_cast hL4
  push_cast
  constructor <;> linarith

/-- **Theorem L for `L22`**: `St(6; L22)` covers `11/2 ≤ z_1 ≤ 10`, `z_2 ≥ (128/11) z_1`. -/
theorem zoneL22 (hSt : Delta5.K7.St 6 L22) :
    Delta5.K7.CovOn (fun w => 11 / 2 ≤ w 0 ∧ w 0 ≤ 10 ∧ 128 / 11 * w 0 ≤ w 1) := by
  intro w hm hw hR
  obtain ⟨ha, hb, hc⟩ := hR
  have hw0 : 0 < w 0 := by linarith
  have hw1 : 0 < w 1 := lt_of_lt_of_le one_pos (hw 1)
  obtain ⟨r, hrd⟩ : ∃ r : ℝ, r = w 0 / w 1 := ⟨_, rfl⟩
  have hr0 : 0 < r := by rw [hrd]; exact div_pos hw0 hw1
  have hr1 : r ≤ 11 / 128 := by
    rw [hrd, div_le_iff₀ hw1]; linarith
  have hpos : 0 ≤ 17 / 18 - 13 / 9 * r := by linarith
  obtain ⟨hu1, hu2⟩ := lap_bounds hpos hr0
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = ⌈(17 / 18 - 13 / 9 * r) / r⌉₊ := ⟨_, rfl⟩
  rw [← hN] at hu1 hu2
  have key : ∀ e ∈ L22, ∃ (L : ℤ) (k : ℕ), k < 2 ∧ ∀ τ : ℝ, (e.2 : ℝ) + 1 / 9 ≤ τ →
      τ ≤ (e.2 : ℝ) + 8 / 9 →
      ((L : ℝ) + 1 / 9 ≤ (e.1 : ℝ) * ((N : ℝ) * r) + τ * r ∧
        (e.1 : ℝ) * ((N : ℝ) * r) + τ * r ≤ (L : ℝ) + 8 / 9) ∧
      ((k : ℝ) + 1 / 9) * w 0 ≤ (e.1 : ℝ) * ((N : ℝ) * r) + τ * r ∧
      (e.1 : ℝ) * ((N : ℝ) * r) + τ * r ≤ ((k : ℝ) + 8 / 9) * w 0 := by
    intro e he
    have hal : alignL e.1 e.2 (e.1 - 1) = true := (List.all_eq_true.1 L22_ok) e he
    obtain ⟨L, hL⟩ : ∃ L : ℕ, L = e.1 - 1 := ⟨_, rfl⟩
    rw [← hL] at hal
    obtain ⟨hL1, hL4, hall⟩ := align_sound e.1 e.2 L hal
    refine ⟨(L : ℤ), 0, by norm_num, fun τ t1 t2 => ?_⟩
    obtain ⟨y1, y2⟩ := hall r ((N : ℝ) * r) τ hr0.le hr1 hu1 hu2 t1 t2
    have hLz : (((L : ℤ)) : ℝ) = (L : ℝ) := Int.cast_natCast L
    rw [hLz]
    obtain ⟨c1, c2⟩ := clock_L22 ha hb hL1 hL4 y1 y2
    exact ⟨⟨y1, y2⟩, c1, c2⟩
  subst hrd
  exact land_covered L22 hSt w hm hw N key

end Delta5.Written
