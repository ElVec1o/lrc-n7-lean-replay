import LRSpectrumFull.Delta5.Plan.All.Written.ULow

/-!
# Written.PU: Theorem U' on the enriched lists `R_17, R_29, R_65` (tile F3 = `P_U'`) (WRITTEN, NOT COMPILED)

(LEAN_WRITTEN, Sonnet 5.5, 2026-12-26.  NO `sorry` in this file.)

Source: ROUND7/PU_PRIME/PROOFS.md section 1 (Theorem U' and variant U''), ROUND7/K6_P3/REPORT.md section 3 (`St 6 C_65` is FALSE, so
the enriched list `R_65` must be used, and `R_17`, `R_29` likewise), `align3.rs`.

**Statement** (`PU'`, as `Route.lean`):  `CovOn (11/2 ≤ z_1 ≤ 31/4, (59/5) z_1 ≤ z_2 ≤ 60 z_1)`, from
`St 6 R17`, `St 6 R29`, `St 6 R65` (the three list statements are EXTERNAL HYPOTHESES, see `Hyp.lean`:
their truth is not decided, only f64 engine runs and annealers; no certificate exists).

**Proof.**  `r = z_1/z_2 ∈ I_K = [r0, r1]`, `x0(r)` the affine function with `x0(r0) = (1 - r0)/9`, `x0(r1) = 2(1 - r1)/9 - r1`,
`N = ⌈(1 + x0(r))/r⌉`, `u = N r ∈ [1 + x0, 1 + x0 + r]`.  For each entry `(j, κ)` the Boolean test `alignB` (four rational inequalities,
at `r0` and `r1`, for some lap `L ∈ {1..4}`) gives, by affinity (`aff_ge`, `aff_le`), `y = j u + τ r ∈ [L + 1/9, L + 8/9]` for all `r ∈ I_K`.
Clock (round 0): `L + 1/9 ≥ 10/9 ≥ z_1/9` (as `z_1 ≤ 31/4`) and `L + 8/9 ≤ 44/9 ≤ 8 z_1/9` (as `z_1 ≥ 11/2`).
The alignment is checked by `decide +kernel` on the data below (EXACT in `align3.rs` and re-checked in Python by this seat).
-/

open CoveringAtInfinity

namespace Delta5.Written

/-! ## the data -/

/-- the list `R17` for I_17 = [2/35, 5/59], 40 entries (PU_PRIME/list_2_35_5_59.txt) -/
def R17 : List (ℕ × ℤ) :=
  [
  (1, 0), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (1, 18), (1, 19),
  (2, -13), (2, -12), (2, -11), (2, -10), (2, -9), (2, -1), (2, 0), (2, 1), (2, 2), (2, 3),
  (2, 4), (2, 16), (3, -14), (3, -13), (3, -12), (3, -3), (3, -2), (3, -1), (3, 0), (3, 1),
  (3, 2), (3, 14), (4, -16), (4, -15), (4, -4), (4, -3), (4, -2), (4, -1), (4, 0), (5, -17)]

/-- the list `R29` for I_29 = [2/71, 2/35], 56 entries (PU_PRIME/list_2_71_2_35.txt) -/
def R29 : List (ℕ × ℤ) :=
  [
  (1, 0), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (1, 9),
  (1, 10), (1, 11), (2, -21), (2, -20), (2, -19), (2, -18), (2, -17), (2, -16), (2, -15), (2, -3),
  (2, -2), (2, -1), (2, 0), (2, 1), (2, 2), (2, 3), (2, 4), (2, 5), (2, 6), (2, 7),
  (3, -23), (3, -22), (3, -21), (3, -20), (3, -6), (3, -5), (3, -4), (3, -3), (3, -2), (3, -1),
  (3, 0), (3, 1), (3, 2), (3, 3), (4, -26), (4, -25), (4, -8), (4, -7), (4, -6), (4, -5),
  (4, -4), (4, -3), (4, -2), (4, -1), (4, 0), (5, -29)]

/-- the list `R65` for I_65 = [1/60, 2/71], 172 entries (PU_PRIME/list_1_60_2_71.txt) -/
def R65 : List (ℕ × ℤ) :=
  [
  (1, 0), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (1, 9),
  (1, 10), (1, 11), (1, 12), (1, 13), (1, 14), (1, 15), (1, 16), (1, 17), (1, 18), (1, 19),
  (1, 20), (1, 21), (1, 22), (1, 23), (2, -45), (2, -44), (2, -43), (2, -42), (2, -41), (2, -40),
  (2, -39), (2, -38), (2, -37), (2, -36), (2, -35), (2, -34), (2, -33), (2, -32), (2, -31), (2, -30),
  (2, -29), (2, -28), (2, -27), (2, -26), (2, -25), (2, -24), (2, -23), (2, -6), (2, -5), (2, -4),
  (2, -3), (2, -2), (2, -1), (2, 0), (2, 1), (2, 2), (2, 3), (2, 4), (2, 5), (2, 6),
  (2, 7), (2, 8), (2, 9), (2, 10), (2, 11), (2, 12), (2, 13), (2, 14), (2, 15), (3, -51),
  (3, -50), (3, -49), (3, -48), (3, -47), (3, -46), (3, -45), (3, -44), (3, -43), (3, -42), (3, -41),
  (3, -40), (3, -39), (3, -38), (3, -37), (3, -36), (3, -35), (3, -34), (3, -33), (3, -32), (3, -31),
  (3, -13), (3, -12), (3, -11), (3, -10), (3, -9), (3, -8), (3, -7), (3, -6), (3, -5), (3, -4),
  (3, -3), (3, -2), (3, -1), (3, 0), (3, 1), (3, 2), (3, 3), (3, 4), (3, 5), (3, 6),
  (3, 7), (4, -58), (4, -57), (4, -56), (4, -55), (4, -54), (4, -53), (4, -52), (4, -51), (4, -50),
  (4, -49), (4, -48), (4, -47), (4, -46), (4, -45), (4, -44), (4, -43), (4, -42), (4, -41), (4, -40),
  (4, -39), (4, -38), (4, -19), (4, -18), (4, -17), (4, -16), (4, -15), (4, -14), (4, -13), (4, -12),
  (4, -11), (4, -10), (4, -9), (4, -8), (4, -7), (4, -6), (4, -5), (4, -4), (4, -3), (4, -2),
  (4, -1), (4, 0), (5, -65), (5, -64), (5, -63), (5, -62), (5, -61), (5, -60), (5, -59), (5, -58),
  (5, -57), (5, -56), (5, -55), (5, -54), (5, -53), (5, -52), (5, -51), (5, -50), (5, -49), (5, -48),
  (5, -47), (5, -46)]

/-! ## the alignment test and the proof -/

/-- alignment test of one entry on `I_K = [r0, r1]` (the affine start `x0` is fixed by its two end values) -/
def alignB (r0 r1 : ℚ) (j : ℕ) (κ : ℤ) : Bool :=
  ([1, 2, 3, 4] : List ℕ).any fun L =>
    decide ((((L : ℚ) + 1 / 9 ≤ (j : ℚ) * (1 + (1 - r0) / 9) + ((κ : ℚ) + 1 / 9) * r0) ∧
      ((L : ℚ) + 1 / 9 ≤ (j : ℚ) * (1 + (2 * (1 - r1) / 9 - r1)) + ((κ : ℚ) + 1 / 9) * r1)) ∧
      (((j : ℚ) * (1 + (1 - r0) / 9 + r0) + ((κ : ℚ) + 8 / 9) * r0 ≤ (L : ℚ) + 8 / 9) ∧
      ((j : ℚ) * (1 + (2 * (1 - r1) / 9 - r1) + r1) + ((κ : ℚ) + 8 / 9) * r1 ≤ (L : ℚ) + 8 / 9)))

/-- soundness of `alignB`: a lap `L ∈ {1..4}` valid for the whole interval `[r0, r1]` -/
theorem alignB_sound (r0 r1 : ℚ) (h0 : 0 ≤ r0) (j : ℕ) (κ : ℤ) (h : alignB r0 r1 j κ = true) :
    ∃ L : ℕ, 1 ≤ L ∧ L ≤ 4 ∧ ∀ (sl r x0 u τ : ℝ),
      sl * ((r1 : ℝ) - r0) = (2 * (1 - (r1 : ℝ)) / 9 - r1) - (1 - (r0 : ℝ)) / 9 →
      (r0 : ℝ) ≤ r → r ≤ r1 → x0 = (1 - (r0 : ℝ)) / 9 + (r - r0) * sl → 1 + x0 ≤ u → u ≤ 1 + x0 + r →
      (κ : ℝ) + 1 / 9 ≤ τ → τ ≤ (κ : ℝ) + 8 / 9 →
      (L : ℝ) + 1 / 9 ≤ (j : ℝ) * u + τ * r ∧ (j : ℝ) * u + τ * r ≤ (L : ℝ) + 8 / 9 := by
  unfold alignB at h
  simp only [List.any_eq_true, decide_eq_true_eq] at h
  obtain ⟨L, hL, ⟨q1, q2⟩, ⟨q3, q4⟩⟩ := h
  have hL14 : 1 ≤ L ∧ L ≤ 4 := by simp at hL; omega
  refine ⟨L, hL14.1, hL14.2, fun sl r x0 u τ hsl hr0 hr1 hx0 hu1 hu2 ht1 ht2 => ?_⟩
  have p1 : (L : ℝ) + 1 / 9 ≤ (j : ℝ) * (1 + (1 - (r0 : ℝ)) / 9) + ((κ : ℝ) + 1 / 9) * r0 := by
    have h' := (Rat.cast_le (K := ℝ)).2 q1; push_cast at h'; first | exact h' | linarith
  have p2 : (L : ℝ) + 1 / 9 ≤ (j : ℝ) * (1 + (2 * (1 - (r1 : ℝ)) / 9 - r1)) + ((κ : ℝ) + 1 / 9) * r1 := by
    have h' := (Rat.cast_le (K := ℝ)).2 q2; push_cast at h'; first | exact h' | linarith
  have p3 : (j : ℝ) * (1 + (1 - (r0 : ℝ)) / 9 + r0) + ((κ : ℝ) + 8 / 9) * r0 ≤ (L : ℝ) + 8 / 9 := by
    have h' := (Rat.cast_le (K := ℝ)).2 q3; push_cast at h'; first | exact h' | linarith
  have p4 : (j : ℝ) * (1 + (2 * (1 - (r1 : ℝ)) / 9 - r1) + r1) + ((κ : ℝ) + 8 / 9) * r1 ≤ (L : ℝ) + 8 / 9 := by
    have h' := (Rat.cast_le (K := ℝ)).2 q4; push_cast at h'; first | exact h' | linarith
  have hr00 : (0 : ℝ) ≤ r0 := by exact_mod_cast h0
  have hrnn : 0 ≤ r := le_trans hr00 hr0
  have hjn : (0 : ℝ) ≤ j := Nat.cast_nonneg _
  have hd0 : (0 : ℝ) ≤ (r1 : ℝ) - r0 := by linarith
  -- lower end
  have A1 := mul_le_mul_of_nonneg_left hu1 hjn
  have C1 := mul_le_mul_of_nonneg_right ht1 hrnn
  have e1 : (j : ℝ) * (1 + x0) + ((κ : ℝ) + 1 / 9) * r =
      ((j : ℝ) * (1 + (1 - (r0 : ℝ)) / 9) + ((κ : ℝ) + 1 / 9) * r0) +
        ((j : ℝ) * sl + ((κ : ℝ) + 1 / 9)) * (r - r0) := by rw [hx0]; ring
  have e2 : ((j : ℝ) * (1 + (1 - (r0 : ℝ)) / 9) + ((κ : ℝ) + 1 / 9) * r0) +
        ((j : ℝ) * sl + ((κ : ℝ) + 1 / 9)) * ((r1 : ℝ) - r0) =
      (j : ℝ) * (1 + (2 * (1 - (r1 : ℝ)) / 9 - r1)) + ((κ : ℝ) + 1 / 9) * r1 := by
    linear_combination (j : ℝ) * hsl
  have f1 := aff_ge (A := (j : ℝ) * (1 + (1 - (r0 : ℝ)) / 9) + ((κ : ℝ) + 1 / 9) * r0)
    (B := (j : ℝ) * sl + ((κ : ℝ) + 1 / 9)) (c := (L : ℝ) + 1 / 9) (d := (r1 : ℝ) - r0) (s := r - r0)
    p1 (by rw [e2]; exact p2) (by linarith) (by linarith)
  -- upper end
  have A2 := mul_le_mul_of_nonneg_left hu2 hjn
  have C2 := mul_le_mul_of_nonneg_right ht2 hrnn
  have e3 : (j : ℝ) * (1 + x0 + r) + ((κ : ℝ) + 8 / 9) * r =
      ((j : ℝ) * (1 + (1 - (r0 : ℝ)) / 9 + r0) + ((κ : ℝ) + 8 / 9) * r0) +
        ((j : ℝ) * sl + (j : ℝ) + ((κ : ℝ) + 8 / 9)) * (r - r0) := by rw [hx0]; ring
  have e4 : ((j : ℝ) * (1 + (1 - (r0 : ℝ)) / 9 + r0) + ((κ : ℝ) + 8 / 9) * r0) +
        ((j : ℝ) * sl + (j : ℝ) + ((κ : ℝ) + 8 / 9)) * ((r1 : ℝ) - r0) =
      (j : ℝ) * (1 + (2 * (1 - (r1 : ℝ)) / 9 - r1) + r1) + ((κ : ℝ) + 8 / 9) * r1 := by
    linear_combination (j : ℝ) * hsl
  have f2 := aff_le (A := (j : ℝ) * (1 + (1 - (r0 : ℝ)) / 9 + r0) + ((κ : ℝ) + 8 / 9) * r0)
    (B := (j : ℝ) * sl + (j : ℝ) + ((κ : ℝ) + 8 / 9)) (c := (L : ℝ) + 8 / 9) (d := (r1 : ℝ) - r0) (s := r - r0)
    p3 (by rw [e4]; exact p4) (by linarith) (by linarith)
  constructor
  · first | linarith | nlinarith [A1, C1, e1, f1]
  · first | linarith | nlinarith [A2, C2, e3, f2]

/-- one interval `I_K = [r0, r1]` with its list: `St 6 l` gives the tile `z_1 ∈ [11/2, 31/4]`, `z_1/z_2 ∈ [r0, r1]` -/
theorem pu_part (l : List (ℕ × ℤ)) (r0 r1 : ℚ) (h0 : 0 < r0) (hr : r0 < r1) (h1 : r1 ≤ 1 / 10)
    (hl : ∀ e ∈ l, alignB r0 r1 e.1 e.2 = true) (hSt : Delta5.K7.St 6 l) :
    Delta5.K7.CovOn (fun w => 11 / 2 ≤ w 0 ∧ w 0 ≤ 31 / 4 ∧ (r0 : ℝ) ≤ w 0 / w 1 ∧ w 0 / w 1 ≤ (r1 : ℝ)) := by
  intro w hm hw hR
  obtain ⟨ha, hb, hrl, hru⟩ := hR
  have hw0 : 0 < w 0 := by linarith
  have hw1 : 0 < w 1 := lt_of_lt_of_le one_pos (hw 1)
  obtain ⟨r, hrd⟩ : ∃ r : ℝ, r = w 0 / w 1 := ⟨_, rfl⟩
  rw [← hrd] at hrl hru
  have hr00 : (0 : ℝ) < r0 := by exact_mod_cast h0
  have hr01 : (r0 : ℝ) < r1 := by exact_mod_cast hr
  have hr10 : (r1 : ℝ) ≤ 1 / 10 := by
    have h' := (Rat.cast_le (K := ℝ)).2 h1; push_cast at h'; linarith
  have hr0 : 0 < r := lt_of_lt_of_le hr00 hrl
  have hne : (r1 : ℝ) - r0 ≠ 0 := (sub_pos.2 hr01).ne'
  obtain ⟨sl, hsl⟩ : ∃ sl : ℝ, sl * ((r1 : ℝ) - r0) =
      (2 * (1 - (r1 : ℝ)) / 9 - r1) - (1 - (r0 : ℝ)) / 9 :=
    ⟨((2 * (1 - (r1 : ℝ)) / 9 - r1) - (1 - (r0 : ℝ)) / 9) / ((r1 : ℝ) - r0), by
      field_simp⟩
  obtain ⟨x0, hx0⟩ : ∃ x0 : ℝ, x0 = (1 - (r0 : ℝ)) / 9 + (r - r0) * sl := ⟨_, rfl⟩
  -- `1 + x0 ≥ 0` (affine; positive at both ends)
  have hpos : 0 ≤ 1 + x0 := by
    have f := aff_ge (A := 1 + (1 - (r0 : ℝ)) / 9) (B := sl) (c := 0) (d := (r1 : ℝ) - r0) (s := r - r0)
      (by linarith) (by linarith [hsl]) (by linarith) (by linarith)
    have e : 1 + x0 = 1 + (1 - (r0 : ℝ)) / 9 + sl * (r - r0) := by rw [hx0]; ring
    linarith
  obtain ⟨hu1, hu2⟩ := lap_bounds hpos hr0
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = ⌈(1 + x0) / r⌉₊ := ⟨_, rfl⟩
  rw [← hN] at hu1 hu2
  have key : ∀ e ∈ l, ∃ (L : ℤ) (k : ℕ), k < 2 ∧ ∀ τ : ℝ, (e.2 : ℝ) + 1 / 9 ≤ τ →
      τ ≤ (e.2 : ℝ) + 8 / 9 →
      ((L : ℝ) + 1 / 9 ≤ (e.1 : ℝ) * ((N : ℝ) * r) + τ * r ∧
        (e.1 : ℝ) * ((N : ℝ) * r) + τ * r ≤ (L : ℝ) + 8 / 9) ∧
      ((k : ℝ) + 1 / 9) * w 0 ≤ (e.1 : ℝ) * ((N : ℝ) * r) + τ * r ∧
      (e.1 : ℝ) * ((N : ℝ) * r) + τ * r ≤ ((k : ℝ) + 8 / 9) * w 0 := by
    intro e he
    obtain ⟨L, hL1, hL4, hall⟩ := alignB_sound r0 r1 h0.le e.1 e.2 (hl e he)
    refine ⟨(L : ℤ), 0, by norm_num, fun τ t1 t2 => ?_⟩
    obtain ⟨y1, y2⟩ := hall sl r x0 ((N : ℝ) * r) τ hsl hrl hru hx0 hu1 hu2 t1 t2
    have hL1' : (1 : ℝ) ≤ L := by exact_mod_cast hL1
    have hL4' : (L : ℝ) ≤ 4 := by exact_mod_cast hL4
    have hL : (((L : ℤ) : ℝ)) = (L : ℝ) := Int.cast_natCast L
    rw [hL]
    refine ⟨⟨y1, y2⟩, ?_, ?_⟩
    · push_cast; linarith
    · push_cast; linarith
  subst hrd
  exact land_covered l hSt w hm hw N key

theorem r17_ok : R17.all (fun e => alignB (2 / 35) (5 / 59) e.1 e.2) = true := by decide +kernel
theorem r29_ok : R29.all (fun e => alignB (2 / 71) (2 / 35) e.1 e.2) = true := by decide +kernel
theorem r65_ok : R65.all (fun e => alignB (1 / 60) (2 / 71) e.1 e.2) = true := by decide +kernel

/-- tile F3 (`P_U'`) -/
def PUp : Prop :=
  Delta5.K7.CovOn (fun w => 11 / 2 ≤ w 0 ∧ w 0 ≤ 31 / 4 ∧ 59 / 5 * w 0 ≤ w 1 ∧ w 1 ≤ 60 * w 0)

/-- **Theorem U'** on the three enriched lists (hypotheses: the three list statements `St 6 R_K`). -/
theorem pu_proof (h17 : Delta5.K7.St 6 R17) (h29 : Delta5.K7.St 6 R29) (h65 : Delta5.K7.St 6 R65) : PUp := by
  intro w hm hw hR
  obtain ⟨ha, hb, hc, hd⟩ := hR
  have hw0 : 0 < w 0 := by linarith
  have hw1 : 0 < w 1 := by linarith
  have hr_lo : (1 / 60 : ℝ) ≤ w 0 / w 1 := by
    rw [le_div_iff₀ hw1]; linarith
  have hr_hi : w 0 / w 1 ≤ (5 / 59 : ℝ) := by
    rw [div_le_iff₀ hw1]; linarith
  by_cases c1 : w 0 / w 1 ≤ 2 / 71
  · refine pu_part R65 (1 / 60) (2 / 71) (by norm_num) (by norm_num) (by norm_num)
      (fun e he => (List.all_eq_true.1 r65_ok) e he) h65 w hm hw ⟨ha, hb, ?_, ?_⟩
    · push_cast; exact hr_lo
    · push_cast; exact c1
  · by_cases c2 : w 0 / w 1 ≤ 2 / 35
    · refine pu_part R29 (2 / 71) (2 / 35) (by norm_num) (by norm_num) (by norm_num)
        (fun e he => (List.all_eq_true.1 r29_ok) e he) h29 w hm hw ⟨ha, hb, ?_, ?_⟩
      · push_cast; linarith
      · push_cast; exact c2
    · refine pu_part R17 (2 / 35) (5 / 59) (by norm_num) (by norm_num) (by norm_num)
        (fun e he => (List.all_eq_true.1 r17_ok) e he) h17 w hm hw ⟨ha, hb, ?_, ?_⟩
      · push_cast; linarith
      · push_cast; exact hr_hi

end Delta5.Written

#print axioms Delta5.Written.pu_proof
