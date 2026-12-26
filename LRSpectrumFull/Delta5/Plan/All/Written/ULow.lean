import LRSpectrumFull.Delta5.Plan.All.Written.SlabU

/-!
# Written.ULow: Theorem U_low (the part of P3 with `z_2 ≥ 320`), from `St 6 L26` (WRITTEN, NOT COMPILED)

(LEAN_WRITTEN, Sonnet 5.5, 2026-12-26.  NO `sorry` in this file.)

Source: ROUND7/K6_P3/REPORT.md section 1 (Theorem U_low), `p3ray.rs`, `ray36.out`.  The 36 cells `z_1 ∈ [1 + i/8, 1 + (i+1)/8]`
carry a threshold `C ≤ 320`, a list `L26` (`refl = false`) or `L26r = {2..6} × {-1}` (`refl = true`, the reflected list, `St 6 L26 → St 6 L26r`
by `st_refl`) and a rational `x0` (EXACT witnesses of `ray36.out`; re-checked in Python by this seat with the same inequalities as `cellB`).

`cellB` is a Boolean test, evaluated by `decide +kernel` (`uCells_ok`); `cell_covered` is its soundness: for `w` in the cell with
`z_2 ≥ C`, put `r = z_1/z_2 ≤ ρ := a1/C`, `N = ⌈x0/r⌉`, `u = N r ∈ [x0, x0 + r]`.  For every entry `(j, κ)` the position
`y = j u + τ r` has the hull `[j x0 + (κ+1/9) r, j x0 + (j+κ+8/9) r]`, affine in `r`, so the tests at `r = 0` and `r = ρ` (four
inequalities for the arc `L`, four for the round `k`) prove the arc and clock conditions of `land_covered` for all `r ∈ (0, ρ]`.
-/

open CoveringAtInfinity

namespace Delta5.Written

/-- the reflected list `{2..6} × {-1}` -/
def L26r : List (ℕ × ℤ) := [(2, -1), (3, -1), (4, -1), (5, -1), (6, -1)]

/-- `St` is invariant under the reflection `X ↦ -X`, `(j, κ) ↦ (j, -κ - 1)`, `τ ↦ -τ`. -/
theorem st_refl {m : ℕ} {l : List (ℕ × ℤ)} (h : Delta5.K7.St m l) :
    Delta5.K7.St m (l.map fun e => (e.1, -e.2 - 1)) := by
  intro v X hv hvm
  obtain ⟨e, he, τ, h1, h2, hg⟩ := h v (fun i => - X i) hv hvm
  refine ⟨(e.1, -e.2 - 1), List.mem_map.2 ⟨e, he, rfl⟩, -τ, ?_, ?_, fun i => ?_⟩
  · push_cast; linarith
  · push_cast; linarith
  · have := hg i
    have eq : (e.1 : ℝ) * (-X i) + τ * v i = -((e.1 : ℝ) * X i + (-τ) * v i) := by ring
    rw [eq, nd_neg] at this
    exact this

theorem st_L26r (h : Delta5.K7.St 6 Delta5.K7.L26) : Delta5.K7.St 6 L26r := by
  have := st_refl h
  have e : Delta5.K7.L26.map (fun e : ℕ × ℤ => (e.1, -e.2 - 1)) = L26r := by decide
  rw [e] at this
  exact this

/-- one cell: `z_1 ∈ [a0, a1]`, `z_2 ≥ C`, reflected list or not, start `x0` -/
structure UCell where
  a0 : ℚ
  a1 : ℚ
  C : ℚ
  refl : Bool
  x0 : ℚ

/-- the test of one entry `(j, κ)` at `r = 0` and `r = ρ`: an arc `L` and a round `k` (clock `[(k+1/9)/…, (k+8/9)/…]`) -/
def entryB (a0 a1 x0 ρ : ℚ) (j : ℕ) (κ : ℤ) : Bool :=
  (List.range 12).any fun L => ([0, 1] : List ℕ).any fun k =>
    decide (((L : ℚ) + 1 / 9 ≤ (j : ℚ) * x0 ∧ (L : ℚ) + 1 / 9 ≤ (j : ℚ) * x0 + ((κ : ℚ) + 1 / 9) * ρ ∧
      (j : ℚ) * x0 ≤ (L : ℚ) + 8 / 9 ∧ (j : ℚ) * x0 + ((j : ℚ) + κ + 8 / 9) * ρ ≤ (L : ℚ) + 8 / 9) ∧
      (((k : ℚ) + 1 / 9) * a1 ≤ (j : ℚ) * x0 ∧ ((k : ℚ) + 1 / 9) * a1 ≤ (j : ℚ) * x0 + ((κ : ℚ) + 1 / 9) * ρ ∧
      (j : ℚ) * x0 ≤ ((k : ℚ) + 8 / 9) * a0 ∧ (j : ℚ) * x0 + ((j : ℚ) + κ + 8 / 9) * ρ ≤ ((k : ℚ) + 8 / 9) * a0))

/-- soundness of `entryB`, in the form needed by `land_covered`: an arc and a round valid for ALL `r ∈ [0, ρ]`. -/
theorem entryB_sound (a0 a1 x0 ρ : ℚ) (j : ℕ) (κ : ℤ) (h : entryB a0 a1 x0 ρ j κ = true) :
    ∃ (L : ℤ) (k : ℕ), k < 2 ∧ ∀ (w0 r u τ : ℝ), (a0 : ℝ) ≤ w0 → w0 ≤ a1 → 0 ≤ r → r ≤ ρ → (x0 : ℝ) ≤ u →
      u ≤ x0 + r → (κ : ℝ) + 1 / 9 ≤ τ → τ ≤ (κ : ℝ) + 8 / 9 →
      ((L : ℝ) + 1 / 9 ≤ (j : ℝ) * u + τ * r ∧ (j : ℝ) * u + τ * r ≤ (L : ℝ) + 8 / 9) ∧
      ((k : ℝ) + 1 / 9) * w0 ≤ (j : ℝ) * u + τ * r ∧ (j : ℝ) * u + τ * r ≤ ((k : ℝ) + 8 / 9) * w0 := by
  unfold entryB at h
  simp only [List.any_eq_true, decide_eq_true_eq] at h
  obtain ⟨L, -, k, hk, ⟨q1, q2, q3, q4⟩, ⟨q5, q6, q7, q8⟩⟩ := h
  have hk2 : k < 2 := by simp at hk; omega
  refine ⟨(L : ℤ), k, hk2, fun w0 r u τ ha hb hr0 hrρ hu1 hu2 ht1 ht2 => ?_⟩
  -- cast the rational facts
  have r1 : (L : ℝ) + 1 / 9 ≤ (j : ℝ) * x0 := by have h' := (Rat.cast_le (K := ℝ)).2 q1; push_cast at h'; first | exact h' | linarith
  have r2 : (L : ℝ) + 1 / 9 ≤ (j : ℝ) * x0 + ((κ : ℝ) + 1 / 9) * ρ := by have h' := (Rat.cast_le (K := ℝ)).2 q2; push_cast at h'; first | exact h' | linarith
  have r3 : (j : ℝ) * x0 ≤ (L : ℝ) + 8 / 9 := by have h' := (Rat.cast_le (K := ℝ)).2 q3; push_cast at h'; first | exact h' | linarith
  have r4 : (j : ℝ) * x0 + ((j : ℝ) + κ + 8 / 9) * ρ ≤ (L : ℝ) + 8 / 9 := by have h' := (Rat.cast_le (K := ℝ)).2 q4; push_cast at h'; first | exact h' | linarith
  have r5 : ((k : ℝ) + 1 / 9) * a1 ≤ (j : ℝ) * x0 := by have h' := (Rat.cast_le (K := ℝ)).2 q5; push_cast at h'; first | exact h' | linarith
  have r6 : ((k : ℝ) + 1 / 9) * a1 ≤ (j : ℝ) * x0 + ((κ : ℝ) + 1 / 9) * ρ := by have h' := (Rat.cast_le (K := ℝ)).2 q6; push_cast at h'; first | exact h' | linarith
  have r7 : (j : ℝ) * x0 ≤ ((k : ℝ) + 8 / 9) * a0 := by have h' := (Rat.cast_le (K := ℝ)).2 q7; push_cast at h'; first | exact h' | linarith
  have r8 : (j : ℝ) * x0 + ((j : ℝ) + κ + 8 / 9) * ρ ≤ ((k : ℝ) + 8 / 9) * a0 := by have h' := (Rat.cast_le (K := ℝ)).2 q8; push_cast at h'; first | exact h' | linarith
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
  -- hull of y = j u + τ r:  lo(r) = j x0 + (κ+1/9) r ≤ y ≤ j x0 + (j+κ+8/9) r = hi(r)
  have hlo : (j : ℝ) * x0 + ((κ : ℝ) + 1 / 9) * r ≤ (j : ℝ) * u + τ * r := by
    have A := mul_le_mul_of_nonneg_left hu1 hj0
    have C := mul_le_mul_of_nonneg_right ht1 hr0
    nlinarith [A, C]
  have hhi : (j : ℝ) * u + τ * r ≤ (j : ℝ) * x0 + ((j : ℝ) + κ + 8 / 9) * r := by
    have A := mul_le_mul_of_nonneg_left hu2 hj0
    have C := mul_le_mul_of_nonneg_right ht2 hr0
    nlinarith [A, C]
  have lo_ge : ∀ c : ℝ, c ≤ (j : ℝ) * x0 → c ≤ (j : ℝ) * x0 + ((κ : ℝ) + 1 / 9) * ρ →
      c ≤ (j : ℝ) * x0 + ((κ : ℝ) + 1 / 9) * r := fun c h0 hd =>
    aff_ge (A := (j : ℝ) * x0) (B := (κ : ℝ) + 1 / 9) (c := c) (d := ρ) (s := r) h0 hd hr0 hrρ
  have hi_le : ∀ c : ℝ, (j : ℝ) * x0 ≤ c → (j : ℝ) * x0 + ((j : ℝ) + κ + 8 / 9) * ρ ≤ c →
      (j : ℝ) * x0 + ((j : ℝ) + κ + 8 / 9) * r ≤ c := fun c h0 hd =>
    aff_le (A := (j : ℝ) * x0) (B := (j : ℝ) + κ + 8 / 9) (c := c) (d := ρ) (s := r) h0 hd hr0 hrρ
  have kk : (0 : ℝ) ≤ (k : ℝ) + 1 / 9 := by positivity
  have kk2 : (0 : ℝ) ≤ (k : ℝ) + 8 / 9 := by positivity
  have s1 := lo_ge _ r1 r2
  have s2 := hi_le _ r3 r4
  have s3 := lo_ge _ r5 r6
  have s4 := hi_le _ r7 r8
  have m1 := mul_le_mul_of_nonneg_left hb kk
  have m2 := mul_le_mul_of_nonneg_left ha kk2
  have hL : (((L : ℤ) : ℝ)) = (L : ℝ) := Int.cast_natCast L
  rw [hL]
  refine ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

/-- the Boolean test of a cell -/
def cellκ (b : Bool) : ℤ := cond b (-1) 0

def cellB (c : UCell) : Bool :=
  decide (0 < c.C ∧ c.C ≤ 320 ∧ 0 ≤ c.x0 ∧ 0 ≤ c.a0) &&
    [2, 3, 4, 5, 6].all fun j => entryB c.a0 c.a1 c.x0 (c.a1 / c.C) j (cellκ c.refl)

lemma mem_L26r (e : ℕ × ℤ) (h : e ∈ L26r) : 2 ≤ e.1 ∧ e.1 ≤ 6 ∧ e.2 = -1 := by
  simp only [L26r, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> simp

/-- the core of a cell, abstract in the shift `κ` and the list `l` -/
theorem cell_core (c : UCell) (κ : ℤ) (l : List (ℕ × ℤ)) (hSt : Delta5.K7.St 6 l)
    (hl : ∀ e ∈ l, 2 ≤ e.1 ∧ e.1 ≤ 6 ∧ e.2 = κ)
    (hok : ∀ j ∈ [2, 3, 4, 5, 6], entryB c.a0 c.a1 c.x0 (c.a1 / c.C) j κ = true)
    (hC : 0 < c.C) (hx : 0 ≤ c.x0) (w : Fin 7 → ℝ) (hm : Monotone w) (hw : ∀ i, 1 ≤ w i)
    (h0 : (c.a0 : ℝ) ≤ w 0) (h1 : w 0 ≤ c.a1) (h2 : (c.C : ℝ) ≤ w 1) : Covered 2 (delta 7) w := by
  have hw0 : 0 < w 0 := lt_of_lt_of_le one_pos (hw 0)
  have hw1 : 0 < w 1 := lt_of_lt_of_le one_pos (hw 1)
  have hCr : (0 : ℝ) < c.C := by exact_mod_cast hC
  have hCne : (c.C : ℝ) ≠ 0 := hCr.ne'
  have ha1 : (0 : ℝ) ≤ c.a1 := by linarith
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = w 0 / w 1 := ⟨_, rfl⟩
  have hr0 : 0 < r := by rw [hr]; exact div_pos hw0 hw1
  have hrρ : r ≤ ((c.a1 / c.C : ℚ) : ℝ) := by
    push_cast
    rw [hr, div_le_iff₀ hw1]
    have e : (c.a1 : ℝ) / c.C * c.C = c.a1 := by field_simp
    have := mul_le_mul_of_nonneg_left h2 (div_nonneg ha1 hCr.le)
    linarith
  have hx0 : (0 : ℝ) ≤ (c.x0 : ℝ) := by exact_mod_cast hx
  obtain ⟨hu1, hu2⟩ := lap_bounds hx0 hr0
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = ⌈(c.x0 : ℝ) / r⌉₊ := ⟨_, rfl⟩
  rw [← hN] at hu1 hu2
  have key : ∀ e ∈ l, ∃ (L : ℤ) (k : ℕ), k < 2 ∧ ∀ τ : ℝ, (e.2 : ℝ) + 1 / 9 ≤ τ →
      τ ≤ (e.2 : ℝ) + 8 / 9 →
      ((L : ℝ) + 1 / 9 ≤ (e.1 : ℝ) * ((N : ℝ) * r) + τ * r ∧
        (e.1 : ℝ) * ((N : ℝ) * r) + τ * r ≤ (L : ℝ) + 8 / 9) ∧
      ((k : ℝ) + 1 / 9) * w 0 ≤ (e.1 : ℝ) * ((N : ℝ) * r) + τ * r ∧
      (e.1 : ℝ) * ((N : ℝ) * r) + τ * r ≤ ((k : ℝ) + 8 / 9) * w 0 := by
    intro e he
    obtain ⟨hj2, hj6, hκ⟩ := hl e he
    have hmem : e.1 ∈ [2, 3, 4, 5, 6] := by simp; omega
    obtain ⟨L, k, hk, hall⟩ := entryB_sound c.a0 c.a1 c.x0 (c.a1 / c.C) e.1 κ (hok e.1 hmem)
    refine ⟨L, k, hk, fun τ t1 t2 => ?_⟩
    have hκ' : (e.2 : ℝ) = κ := by rw [hκ]
    rw [hκ'] at t1 t2
    exact hall (w 0) r ((N : ℝ) * r) τ h0 h1 hr0.le hrρ hu1 hu2 t1 t2
  subst hr
  exact land_covered l hSt w hm hw N key

/-- **soundness of a cell**: `cellB c = true`, `St 6 L26` and `w` in the cell with `z_2 ≥ C` give `Covered`. -/
theorem cell_covered (hSt : Delta5.K7.St 6 Delta5.K7.L26) (c : UCell) (hc : cellB c = true)
    (w : Fin 7 → ℝ) (hm : Monotone w) (hw : ∀ i, 1 ≤ w i)
    (h0 : (c.a0 : ℝ) ≤ w 0) (h1 : w 0 ≤ c.a1) (h2 : (c.C : ℝ) ≤ w 1) : Covered 2 (delta 7) w := by
  unfold cellB at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hc
  obtain ⟨⟨hC, -, hx, -⟩, hall⟩ := hc
  cases hrf : c.refl
  · rw [hrf] at hall
    exact cell_core c 0 Delta5.K7.L26 hSt (fun e he => mem_L26 e he) (fun j hj => hall j hj) hC hx w hm hw h0 h1 h2
  · rw [hrf] at hall
    exact cell_core c (-1) L26r (st_L26r hSt) (fun e he => mem_L26r e he) (fun j hj => hall j hj) hC hx w hm hw
      h0 h1 h2

/-! ## the 36 cells -/

def UCells : List UCell :=
  [
  ⟨(1 : ℚ), (9/8 : ℚ), (16 : ℚ), false, (79/1260 : ℚ)⟩,
  ⟨(9/8 : ℚ), (5/4 : ℚ), (20 : ℚ), false, (5/72 : ℚ)⟩,
  ⟨(5/4 : ℚ), (11/8 : ℚ), (24 : ℚ), false, (193/2520 : ℚ)⟩,
  ⟨(11/8 : ℚ), (3/2 : ℚ), (32 : ℚ), false, (1/12 : ℚ)⟩,
  ⟨(3/2 : ℚ), (13/8 : ℚ), (40 : ℚ), false, (19/210 : ℚ)⟩,
  ⟨(13/8 : ℚ), (7/4 : ℚ), (40 : ℚ), false, (7/72 : ℚ)⟩,
  ⟨(7/4 : ℚ), (15/8 : ℚ), (64 : ℚ), false, (263/2520 : ℚ)⟩,
  ⟨(15/8 : ℚ), (2 : ℚ), (64 : ℚ), false, (1/9 : ℚ)⟩,
  ⟨(2 : ℚ), (17/8 : ℚ), (96 : ℚ), false, (149/1260 : ℚ)⟩,
  ⟨(17/8 : ℚ), (9/4 : ℚ), (128 : ℚ), false, (1/8 : ℚ)⟩,
  ⟨(9/4 : ℚ), (19/8 : ℚ), (160 : ℚ), true, (709/2520 : ℚ)⟩,
  ⟨(19/8 : ℚ), (5/2 : ℚ), (192 : ℚ), false, (5/18 : ℚ)⟩,
  ⟨(5/2 : ℚ), (21/8 : ℚ), (192 : ℚ), false, (5/18 : ℚ)⟩,
  ⟨(21/8 : ℚ), (11/4 : ℚ), (192 : ℚ), true, (709/2520 : ℚ)⟩,
  ⟨(11/4 : ℚ), (23/8 : ℚ), (192 : ℚ), true, (709/2520 : ℚ)⟩,
  ⟨(23/8 : ℚ), (3 : ℚ), (256 : ℚ), false, (5/18 : ℚ)⟩,
  ⟨(3 : ℚ), (25/8 : ℚ), (192 : ℚ), true, (134/315 : ℚ)⟩,
  ⟨(25/8 : ℚ), (13/4 : ℚ), (192 : ℚ), false, (65/72 : ℚ)⟩,
  ⟨(13/4 : ℚ), (27/8 : ℚ), (192 : ℚ), true, (134/315 : ℚ)⟩,
  ⟨(27/8 : ℚ), (7/2 : ℚ), (192 : ℚ), true, (1073/2520 : ℚ)⟩,
  ⟨(7/2 : ℚ), (29/8 : ℚ), (192 : ℚ), true, (1073/2520 : ℚ)⟩,
  ⟨(29/8 : ℚ), (15/4 : ℚ), (192 : ℚ), true, (1073/2520 : ℚ)⟩,
  ⟨(15/4 : ℚ), (31/8 : ℚ), (160 : ℚ), false, (2713/2520 : ℚ)⟩,
  ⟨(31/8 : ℚ), (4 : ℚ), (160 : ℚ), false, (10/9 : ℚ)⟩,
  ⟨(4 : ℚ), (33/8 : ℚ), (256 : ℚ), false, (5/9 : ℚ)⟩,
  ⟨(33/8 : ℚ), (17/4 : ℚ), (256 : ℚ), false, (5/9 : ℚ)⟩,
  ⟨(17/4 : ℚ), (35/8 : ℚ), (256 : ℚ), false, (5/9 : ℚ)⟩,
  ⟨(35/8 : ℚ), (9/2 : ℚ), (256 : ℚ), false, (5/9 : ℚ)⟩,
  ⟨(9/2 : ℚ), (37/8 : ℚ), (256 : ℚ), false, (5/9 : ℚ)⟩,
  ⟨(37/8 : ℚ), (19/4 : ℚ), (256 : ℚ), false, (5/9 : ℚ)⟩,
  ⟨(19/4 : ℚ), (39/8 : ℚ), (256 : ℚ), true, (1073/2520 : ℚ)⟩,
  ⟨(39/8 : ℚ), (5 : ℚ), (256 : ℚ), true, (1073/2520 : ℚ)⟩,
  ⟨(5 : ℚ), (41/8 : ℚ), (320 : ℚ), false, (5/9 : ℚ)⟩,
  ⟨(41/8 : ℚ), (21/4 : ℚ), (320 : ℚ), false, (5/9 : ℚ)⟩,
  ⟨(21/4 : ℚ), (43/8 : ℚ), (320 : ℚ), false, (5/9 : ℚ)⟩,
  ⟨(43/8 : ℚ), (11/2 : ℚ), (320 : ℚ), false, (5/9 : ℚ)⟩]

/-- every cell passes its Boolean test, and its threshold is `≤ 320` (EXACT; `decide +kernel`) -/
theorem uCells_ok : UCells.all cellB = true := by decide +kernel

/-- cell `i` is `[1 + i/8, 1 + (i+1)/8]` -/
def posB : Bool :=
  (List.range 36).all fun i =>
    match UCells[i]? with
    | some c => decide (c.a0 = 1 + (i : ℚ) / 8 ∧ c.a1 = 1 + ((i : ℚ) + 1) / 8)
    | none => false

theorem posB_true : posB = true := by decide +kernel

/-- the tile `P3a` of `ZoneLow`: **Theorem U_low** -/
def ULow : Prop :=
  Delta5.K7.St 6 Delta5.K7.L26 → Delta5.K7.CovOn (fun w => w 0 < 11 / 2 ∧ 320 ≤ w 1)

theorem uLow_proof : ULow := by
  intro hSt w hm hw hR
  obtain ⟨ha, hb⟩ := hR
  have hw0 : (1 : ℝ) ≤ w 0 := hw 0
  have hnn : (0 : ℝ) ≤ (w 0 - 1) * 8 := by linarith
  obtain ⟨i, hi⟩ : ∃ i : ℕ, i = ⌊(w 0 - 1) * 8⌋₊ := ⟨_, rfl⟩
  have hi1 : (i : ℝ) ≤ (w 0 - 1) * 8 := by rw [hi]; exact Nat.floor_le hnn
  have hi2 : (w 0 - 1) * 8 < (i : ℝ) + 1 := by rw [hi]; exact Nat.lt_floor_add_one _
  have hi36 : i < 36 := by
    have : (i : ℝ) < 36 := by linarith
    exact_mod_cast this
  have hpos := List.all_eq_true.1 posB_true i (List.mem_range.2 hi36)
  cases hci : UCells[i]? with
  | none => rw [hci] at hpos; simp at hpos
  | some c =>
    rw [hci] at hpos
    simp only [decide_eq_true_eq] at hpos
    obtain ⟨hc0, hc1⟩ := hpos
    have hmem : c ∈ UCells := List.mem_of_getElem? hci
    have hcb : cellB c = true := List.all_eq_true.1 uCells_ok c hmem
    have hC : (c.C : ℝ) ≤ 320 := by
      unfold cellB at hcb
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcb
      exact_mod_cast hcb.1.2.1
    have e0 : (c.a0 : ℝ) = 1 + (i : ℝ) / 8 := by
      first | (rw [hc0]; push_cast; ring) | (rw [hc0]; push_cast) | simp [hc0]
    have e1 : (c.a1 : ℝ) = 1 + ((i : ℝ) + 1) / 8 := by
      first | (rw [hc1]; push_cast; ring) | (rw [hc1]; push_cast) | simp [hc1]
    exact cell_covered hSt c hcb w hm hw (by rw [e0]; linarith) (by rw [e1]; linarith) (by linarith)

end Delta5.Written

#print axioms Delta5.Written.uLow_proof
