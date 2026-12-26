import LRSpectrumFull.Delta5.K7.Tiles

/-!
# Written.Land: Lemma LAND, the generic "lattice landing" lemma (WRITTEN, NOT COMPILED)

(LEAN_WRITTEN, Sonnet 5.5, 2026-12-26.  Not compiled: the brief forbids running Lean.  NO `sorry` in this file.)

Source: ROUND7/FABLE_P3/PROOFS.md section 1 (Lemma LAND), ROUND7/PU_PRIME/PROOFS.md section 1 (proof of Theorem U'),
ROUND7/LEMMAS_REF/REPORT.md section 3 (Lemma U), ROUND7/K6_P3/REPORT.md section 1 (Theorem U_low).

Setting: sorted speeds `w : Fin 7 → ℝ`, `1 ≤ w i`.  Base runner `w 1` (= z_2), tracked runner `w 0` (= z_1), the five
free runners `w 2 .. w 6` (`v i = w (i+2) / w 1`).  For a lap number `N : ℕ` and an entry `e = (j, κ)` of a list `l` with
`St 6 l` (`Delta5.K7.St`), the time is `t = (j N + τ) / w 1` and the position of `z_1` at that time is
`y = t * w 0 = j (N r) + τ r`, `r = w 0 / w 1`.

`land_covered` is the ONLY analytic engine of `LemmaU`, `SlabU`, `ULow`, `PU`: each caller supplies, for each list
entry, an integer arc `L` and a round `k < 2` with `L + 1/9 ≤ y ≤ L + 8/9` and `(k+1/9) w0 ≤ y ≤ (k+8/9) w0`.
-/

open CoveringAtInfinity

namespace Delta5.Written

/-- the second runner `1 : Fin 7` is `≤` every `i.succ.succ` -/
lemma one_le_succ_succ (i : Fin 5) : (1 : Fin 7) ≤ i.succ.succ := by
  fin_cases i <;> decide

/-- **Lemma LAND.**  If `St 6 l` and, for the lap number `N`, every entry of `l` lands (all `τ` of its window put `z_1`
in one good arc `L` and the clock `y / w 0` in round `k`), then `w` is covered in two rounds at `δ_7 = 1/9`. -/
theorem land_covered (l : List (ℕ × ℤ)) (hSt : Delta5.K7.St 6 l) (w : Fin 7 → ℝ)
    (hm : Monotone w) (hw : ∀ i, 1 ≤ w i) (N : ℕ)
    (hent : ∀ e ∈ l, ∃ (L : ℤ) (k : ℕ), k < 2 ∧ ∀ τ : ℝ, (e.2 : ℝ) + 1 / 9 ≤ τ → τ ≤ (e.2 : ℝ) + 8 / 9 →
      ((L : ℝ) + 1 / 9 ≤ (e.1 : ℝ) * ((N : ℝ) * (w 0 / w 1)) + τ * (w 0 / w 1) ∧
        (e.1 : ℝ) * ((N : ℝ) * (w 0 / w 1)) + τ * (w 0 / w 1) ≤ (L : ℝ) + 8 / 9) ∧
      ((k : ℝ) + 1 / 9) * w 0 ≤ (e.1 : ℝ) * ((N : ℝ) * (w 0 / w 1)) + τ * (w 0 / w 1) ∧
      (e.1 : ℝ) * ((N : ℝ) * (w 0 / w 1)) + τ * (w 0 / w 1) ≤ ((k : ℝ) + 8 / 9) * w 0) :
    Covered 2 (delta 7) w := by
  have hw0 : 0 < w 0 := lt_of_lt_of_le one_pos (hw 0)
  have hw1 : 0 < w 1 := lt_of_lt_of_le one_pos (hw 1)
  have hw0' : w 0 ≠ 0 := hw0.ne'
  have hw1' : w 1 ≠ 0 := hw1.ne'
  have hd : delta 7 = 1 / 9 := by unfold delta; norm_num
  obtain ⟨v, hv⟩ : ∃ v : Fin 5 → ℝ, ∀ i, v i = w i.succ.succ / w 1 :=
    ⟨fun i => w i.succ.succ / w 1, fun _ => rfl⟩
  have hv1 : ∀ i, 1 ≤ v i := by
    intro i; rw [hv]; exact (one_le_div hw1).2 (hm (one_le_succ_succ i))
  have hvm : Monotone v := by
    intro i j hij
    rw [hv, hv]
    exact div_le_div_of_nonneg_right (hm (Fin.succ_le_succ_iff.2 (Fin.succ_le_succ_iff.2 hij))) hw1.le
  obtain ⟨e, he, τ, h1, h2, hnd⟩ := hSt v (fun i => (N : ℝ) * v i) hv1 hvm
  obtain ⟨L, k, hk, hy⟩ := hent e he
  obtain ⟨⟨y1, y2⟩, c1, c2⟩ := hy τ h1 h2
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = ((e.1 : ℝ) * N + τ) / w 1 := ⟨_, rfl⟩
  have htw0 : t * w 0 = (e.1 : ℝ) * ((N : ℝ) * (w 0 / w 1)) + τ * (w 0 / w 1) := by
    rw [ht]; ring
  have htl : (k : ℝ) + 1 / 9 ≤ t := by
    have : ((k : ℝ) + 1 / 9) * w 0 ≤ t * w 0 := by rw [htw0]; exact c1
    exact le_of_mul_le_mul_right this hw0
  have htu : t ≤ (k : ℝ) + 8 / 9 := by
    have : t * w 0 ≤ ((k : ℝ) + 8 / 9) * w 0 := by rw [htw0]; exact c2
    exact le_of_mul_le_mul_right this hw0
  have ht0 : 0 ≤ t := by linarith [show (0 : ℝ) ≤ k from Nat.cast_nonneg k]
  refine ⟨t, ⟨k, hk, by rw [hd]; exact htl, by rw [hd]; linarith⟩, fun i => ?_⟩
  rw [hd]
  refine mem_K_of_le_nd (mul_nonneg ht0 (by linarith [hw i])) ?_
  refine Fin.cases ?_ (fun i' => ?_) i
  · rw [htw0]
    exact Delta5.K7.nd_ge_of_window L _ y1 y2
  · refine Fin.cases ?_ (fun i'' => ?_) i'
    · have e1 : t * w (Fin.succ 0) = (e.1 : ℝ) * N + τ := by
        have h : w (Fin.succ 0) = w 1 := rfl
        rw [h, ht]; field_simp
      rw [e1]
      exact Delta5.K7.nd_ge_of_window ((e.1 : ℤ) * (N : ℤ) + e.2) _ (by push_cast; linarith)
        (by push_cast; linarith)
    · have e2 : t * w i''.succ.succ = (e.1 : ℝ) * ((N : ℝ) * v i'') + τ * v i'' := by
        rw [hv, ht]; ring
      rw [e2]
      exact hnd i''

/-! ## affine bounds on an interval (used by the cell and alignment checkers) -/

/-- an affine function `A + B s` that is `≥ c` at `s = 0` and at `s = d` is `≥ c` on `[0, d]`. -/
lemma aff_ge {A B c d s : ℝ} (h0 : c ≤ A) (hd : c ≤ A + B * d) (hs0 : 0 ≤ s) (hsd : s ≤ d) :
    c ≤ A + B * s := by
  rcases le_total 0 B with hB | hB
  · have := mul_nonneg hB hs0
    linarith
  · have := mul_le_mul_of_nonpos_left hsd hB
    linarith

/-- an affine function `A + B s` that is `≤ c` at `s = 0` and at `s = d` is `≤ c` on `[0, d]`. -/
lemma aff_le {A B c d s : ℝ} (h0 : A ≤ c) (hd : A + B * d ≤ c) (hs0 : 0 ≤ s) (hsd : s ≤ d) :
    A + B * s ≤ c := by
  rcases le_total 0 B with hB | hB
  · have := mul_le_mul_of_nonneg_left hsd hB
    linarith
  · nlinarith [mul_nonneg (neg_nonneg.2 hB) hs0]

/-- the lap number: for `x0 ≥ 0`, `r > 0`, `N = ⌈x0 / r⌉₊` gives `u = N r ∈ [x0, x0 + r]`. -/
lemma lap_bounds {x0 r : ℝ} (hx0 : 0 ≤ x0) (hr : 0 < r) :
    x0 ≤ ((⌈x0 / r⌉₊ : ℕ) : ℝ) * r ∧ ((⌈x0 / r⌉₊ : ℕ) : ℝ) * r ≤ x0 + r := by
  have h1 : x0 / r ≤ (⌈x0 / r⌉₊ : ℝ) := Nat.le_ceil _
  have h2 : (⌈x0 / r⌉₊ : ℝ) < x0 / r + 1 := Nat.ceil_lt_add_one (div_nonneg hx0 hr.le)
  constructor
  · exact (div_le_iff₀ hr).1 h1
  · have := mul_le_mul_of_nonneg_right h2.le hr.le
    have e : (x0 / r + 1) * r = x0 + r := by field_simp
    linarith

end Delta5.Written
