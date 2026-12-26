import LRSpectrumFull.Delta5.Plan.All.Written.Land

/-!
# Written.L22.Align: the list `L22` and its alignment on `(0, 11/128]` (WRITTEN, NOT COMPILED)

(LEAN_L22, Sonnet 5.5, 2026-12-26.  NO `sorry`, NO `native_decide`.)

Source: ROUND7/F3_THEORY/PROOFS.md section 2 (Theorem L, Corollary L22).

Landing below lap 1: `r = z_1/z_2 ∈ (0, 11/128]`, `x0(r) = 1 - y0(r) - r = 17/18 - 13 r / 9` (`y0(r) = 1/18 + 4 r / 9`),
`N = ⌈x0 / r⌉₊`, `u = N r ∈ [x0, x0 + r]`.  For an entry `(j, κ)` at lap `L = j - 1` the position of `z_1` is
`j u + τ r` and the two corner conditions are the affine functions
  `lo(r) = j (17/18 - 13 r/9) + (κ + 1/9) r  ≥ L + 1/9`,   `hi(r) = j (17/18 - 4 r/9) + (κ + 8/9) r ≤ L + 8/9`
at `r = 0` and `r = 11/128`.  They are tested on `ℚ` by `alignL` (Boolean), and `align_sound` turns a `true` into the real statement.
-/

open CoveringAtInfinity

namespace Delta5.Written

/-- the 22 aligned entries: `(2, -6..0)`, `(3, -4..1)`, `(4, -2..2)`, `(5, 0..3)` (F3_THEORY/list_L22.txt) -/
def L22 : List (ℕ × ℤ) :=
  [(2, -6), (2, -5), (2, -4), (2, -3), (2, -2), (2, -1), (2, 0),
   (3, -4), (3, -3), (3, -2), (3, -1), (3, 0), (3, 1),
   (4, -2), (4, -1), (4, 0), (4, 1), (4, 2),
   (5, 0), (5, 1), (5, 2), (5, 3)]

theorem L22_length : L22.length = 22 := by decide

/-- the corner test of entry `(j, κ)` at lap `L`, `1 ≤ L ≤ 4`, at `r = 0` and `r = 11/128` -/
def alignL (j : ℕ) (κ : ℤ) (L : ℕ) : Bool :=
  decide (1 ≤ L ∧ L ≤ 4 ∧
    (((L : ℚ) + 1 / 9 ≤ (j : ℚ) * (17 / 18)) ∧
     ((L : ℚ) + 1 / 9 ≤ (j : ℚ) * (17 / 18 - 13 / 9 * (11 / 128)) + ((κ : ℚ) + 1 / 9) * (11 / 128))) ∧
    (((j : ℚ) * (17 / 18) ≤ (L : ℚ) + 8 / 9) ∧
     ((j : ℚ) * (17 / 18 - 4 / 9 * (11 / 128)) + ((κ : ℚ) + 8 / 9) * (11 / 128) ≤ (L : ℚ) + 8 / 9)))

/-- soundness of `alignL`: on `r ∈ [0, 11/128]`, `u ∈ [x0, x0 + r]`, `τ ∈ [κ + 1/9, κ + 8/9]`, the position `j u + τ r`
lies in `[L + 1/9, L + 8/9]`. -/
theorem align_sound (j : ℕ) (κ : ℤ) (L : ℕ) (h : alignL j κ L = true) :
    1 ≤ L ∧ L ≤ 4 ∧ ∀ (r u τ : ℝ), 0 ≤ r → r ≤ 11 / 128 →
      17 / 18 - 13 / 9 * r ≤ u → u ≤ 17 / 18 - 13 / 9 * r + r →
      (κ : ℝ) + 1 / 9 ≤ τ → τ ≤ (κ : ℝ) + 8 / 9 →
      (L : ℝ) + 1 / 9 ≤ (j : ℝ) * u + τ * r ∧ (j : ℝ) * u + τ * r ≤ (L : ℝ) + 8 / 9 := by
  unfold alignL at h
  simp only [decide_eq_true_eq] at h
  obtain ⟨hL1, hL4, ⟨q1, q2⟩, ⟨q3, q4⟩⟩ := h
  refine ⟨hL1, hL4, fun r u τ hr0 hr1 hu1 hu2 ht1 ht2 => ?_⟩
  have p1 : (L : ℝ) + 1 / 9 ≤ (j : ℝ) * (17 / 18) := by
    have h' := (Rat.cast_le (K := ℝ)).2 q1; push_cast at h'; first | exact h' | linarith
  have p2 : (L : ℝ) + 1 / 9 ≤ (j : ℝ) * (17 / 18 - 13 / 9 * (11 / 128)) + ((κ : ℝ) + 1 / 9) * (11 / 128) := by
    have h' := (Rat.cast_le (K := ℝ)).2 q2; push_cast at h'; first | exact h' | linarith
  have p3 : (j : ℝ) * (17 / 18) ≤ (L : ℝ) + 8 / 9 := by
    have h' := (Rat.cast_le (K := ℝ)).2 q3; push_cast at h'; first | exact h' | linarith
  have p4 : (j : ℝ) * (17 / 18 - 4 / 9 * (11 / 128)) + ((κ : ℝ) + 8 / 9) * (11 / 128) ≤ (L : ℝ) + 8 / 9 := by
    have h' := (Rat.cast_le (K := ℝ)).2 q4; push_cast at h'; first | exact h' | linarith
  have hjn : (0 : ℝ) ≤ j := Nat.cast_nonneg _
  have A1 := mul_le_mul_of_nonneg_left hu1 hjn
  have C1 := mul_le_mul_of_nonneg_right ht1 hr0
  have A2 := mul_le_mul_of_nonneg_left hu2 hjn
  have C2 := mul_le_mul_of_nonneg_right ht2 hr0
  have f1 := aff_ge (A := (j : ℝ) * (17 / 18)) (B := (j : ℝ) * (-13 / 9) + ((κ : ℝ) + 1 / 9))
    (c := (L : ℝ) + 1 / 9) (d := 11 / 128) (s := r) p1 (by linarith [p2]) hr0 hr1
  have f2 := aff_le (A := (j : ℝ) * (17 / 18)) (B := (j : ℝ) * (-4 / 9) + ((κ : ℝ) + 8 / 9))
    (c := (L : ℝ) + 8 / 9) (d := 11 / 128) (s := r) p3 (by linarith [p4]) hr0 hr1
  constructor
  · first | linarith | nlinarith [A1, C1, f1]
  · first | linarith | nlinarith [A2, C2, f2]

/-- all 22 entries are aligned at lap `j - 1` (kernel evaluation on `ℚ`) -/
theorem L22_ok : L22.all (fun e => alignL e.1 e.2 (e.1 - 1)) = true := by decide +kernel

end Delta5.Written
