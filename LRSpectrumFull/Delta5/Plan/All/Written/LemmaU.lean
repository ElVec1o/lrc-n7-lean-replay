import LRSpectrumFull.Delta5.Plan.All.Written.Land

/-!
# Written.LemmaU: Lemma U (tile T3), proved from `St 6 L26` and `Land.land_covered` (WRITTEN, NOT COMPILED)

(LEAN_WRITTEN, Sonnet 5.5, 2026-12-26.  NO `sorry` in this file.)

Statement (`Delta5.K7.LemmaU`): `St 6 L26 → CovOn (31/4 ≤ w 0 ∧ 59/5 * w 0 ≤ w 1)`.

Hand proof (ROUND7/LEMMAS_REF/REPORT.md section 3, referee-confirmed; one EXACT re-check of 9,021 pairs):
`r = z_1 / z_2 ≤ 5/59`, `n = ⌈(z_1 - 1)/18⌉`, `x0 = (1 - r)/18`, `N = ⌈(n + x0)/r⌉`, `u = N r ∈ [n + x0, n + x0 + r]`.
Entry `(j, 0)`, `j = 2..6`: `y = j u + τ r ∈ [j n + 1/9, j n + 8/9]` (the window `entryU_window`: lower end uses `j x0 ≥ 2 x0 = (1-r)/9`,
upper end uses `j (x0 + r) ≤ 6 (x0 + r)` and `r ≤ 5/59`).  Clock (round 0): `(2n + 1/9)/z_1 ≥ 1/9` iff `z_1 ≤ 18 n + 1`
(from `n ≥ (z_1 - 1)/18`), and `(6 n + 8/9)/z_1 ≤ 8/9` iff `8 z_1 ≥ 54 n + 8` (`hclock`: for `z_1 ≥ 59/5` from `n < (z_1-1)/18 + 1`;
below `59/5` the integer `n` is `1` and `z_1 ≥ 31/4` gives `62 ≤ 8 z_1`).
-/

open CoveringAtInfinity

namespace Delta5.Written

/-- membership in `L26 = {2,..,6} × {0}` -/
lemma mem_L26 (e : ℕ × ℤ) (h : e ∈ Delta5.K7.L26) : 2 ≤ e.1 ∧ e.1 ≤ 6 ∧ e.2 = 0 := by
  simp only [Delta5.K7.L26, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> simp

/-- the window arithmetic of one entry `(j, 0)`, `2 ≤ j ≤ 6`, abstract in `j n u r τ`. -/
lemma entryU_window (j n u r τ : ℝ) (hj2 : 2 ≤ j) (hj6 : j ≤ 6) (hr0 : 0 ≤ r) (hr : r ≤ 5 / 59)
    (hu1 : n + (1 - r) / 18 ≤ u) (hu2 : u ≤ n + (1 - r) / 18 + r) (ht1 : 1 / 9 ≤ τ) (ht2 : τ ≤ 8 / 9) :
    j * n + 1 / 9 ≤ j * u + τ * r ∧ j * u + τ * r ≤ j * n + 8 / 9 := by
  have hj0 : 0 ≤ j := by linarith
  have hx0 : 0 ≤ (1 - r) / 18 := by linarith
  have A := mul_le_mul_of_nonneg_left hu1 hj0
  have B := mul_le_mul_of_nonneg_right hj2 hx0
  have C := mul_le_mul_of_nonneg_right ht1 hr0
  have A2 := mul_le_mul_of_nonneg_left hu2 hj0
  have B2 := mul_le_mul_of_nonneg_right hj6 (show 0 ≤ (1 - r) / 18 + r by linarith)
  have C2 := mul_le_mul_of_nonneg_right ht2 hr0
  constructor
  · nlinarith [A, B, C]
  · nlinarith [A2, B2, C2]

/-- **Lemma U** (tile T3): `St 6 L26 → CovOn (31/4 ≤ z_1 ∧ (59/5) z_1 ≤ z_2)`. -/
theorem lemmaU_proof : Delta5.K7.LemmaU := by
  intro hSt w hm hw hR
  obtain ⟨ha, hb⟩ := hR
  have hw0 : 0 < w 0 := by linarith
  have hw1 : 0 < w 1 := by linarith
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = w 0 / w 1 := ⟨_, rfl⟩
  have hr0 : 0 < r := by rw [hr]; exact div_pos hw0 hw1
  have hr59 : r ≤ 5 / 59 := by
    rw [hr, div_le_iff₀ hw1]; linarith
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = ⌈(w 0 - 1) / 18⌉₊ := ⟨_, rfl⟩
  have hnl : (w 0 - 1) / 18 ≤ (n : ℝ) := by rw [hn]; exact Nat.le_ceil _
  have hnu : (n : ℝ) < (w 0 - 1) / 18 + 1 := by
    rw [hn]; exact Nat.ceil_lt_add_one (by linarith)
  have hn1 : (1 : ℝ) ≤ n := by
    have : 0 < n := by rw [hn]; exact Nat.ceil_pos.2 (by linarith)
    exact_mod_cast this
  have hclock : 54 * (n : ℝ) + 8 ≤ 8 * w 0 := by
    by_cases h : 59 / 5 ≤ w 0
    · linarith
    · have h2 : (n : ℝ) < 2 := by linarith
      have h2' : n < 2 := by exact_mod_cast h2
      have h1' : 1 ≤ n := by exact_mod_cast hn1
      have hn1' : n = 1 := by omega
      rw [hn1']; push_cast; linarith
  have hx0 : 0 ≤ (n : ℝ) + (1 - r) / 18 := by linarith
  obtain ⟨hu1, hu2⟩ := lap_bounds hx0 hr0
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = ⌈((n : ℝ) + (1 - r) / 18) / r⌉₊ := ⟨_, rfl⟩
  rw [← hN] at hu1 hu2
  have key : ∀ e ∈ Delta5.K7.L26, ∃ (L : ℤ) (k : ℕ), k < 2 ∧ ∀ τ : ℝ, (e.2 : ℝ) + 1 / 9 ≤ τ →
      τ ≤ (e.2 : ℝ) + 8 / 9 →
      ((L : ℝ) + 1 / 9 ≤ (e.1 : ℝ) * ((N : ℝ) * r) + τ * r ∧
        (e.1 : ℝ) * ((N : ℝ) * r) + τ * r ≤ (L : ℝ) + 8 / 9) ∧
      ((k : ℝ) + 1 / 9) * w 0 ≤ (e.1 : ℝ) * ((N : ℝ) * r) + τ * r ∧
      (e.1 : ℝ) * ((N : ℝ) * r) + τ * r ≤ ((k : ℝ) + 8 / 9) * w 0 := by
    intro e he
    obtain ⟨hj2, hj6, hκ⟩ := mem_L26 e he
    have hj2' : (2 : ℝ) ≤ e.1 := by exact_mod_cast hj2
    have hj6' : (e.1 : ℝ) ≤ 6 := by exact_mod_cast hj6
    have hκ' : (e.2 : ℝ) = 0 := by rw [hκ]; simp
    refine ⟨(e.1 : ℤ) * (n : ℤ), 0, by norm_num, fun τ h1 h2 => ?_⟩
    rw [hκ'] at h1 h2
    have win := entryU_window (e.1 : ℝ) n ((N : ℝ) * r) r τ hj2' hj6' hr0.le hr59 hu1 hu2
      (by linarith) (by linarith)
    have n0 : (0 : ℝ) ≤ n := by linarith
    have c1 := mul_le_mul_of_nonneg_right hj2' n0
    have c2 := mul_le_mul_of_nonneg_right hj6' n0
    push_cast
    refine ⟨⟨win.1, win.2⟩, ?_, ?_⟩
    · nlinarith [win.1, c1]
    · nlinarith [win.2, c2]
  subst hr
  exact land_covered Delta5.K7.L26 hSt w hm hw N key

end Delta5.Written

#print axioms Delta5.Written.lemmaU_proof
