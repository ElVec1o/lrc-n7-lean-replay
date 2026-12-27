import LRSpectrumFull.Delta5.N7.P3.Defs

/-!
# N7.P3.Land: the Boolean test of a LAND box and its soundness (LEAN_P3, 2026-12-27; WRITTEN, NOT COMPILED)

A LAND box is `[a0,a1] × [c0,c1]` (in `(z_1, z_2)`) with a list `l` and an integer `N` (`p3ledger.rs`, `land_ok`).
For every entry `(j, κ)` of the list, with `M = j N + κ` (a rational here, `≥ 0` tested):
* `tlo = (M + 1/9)/c1`, `thi = (M + 8/9)/c0` bound the clock `t = (j N + τ)/z_2` (clock in round `k ∈ {0,1}`: `[k+1/9, k+8/9]`);
* `a0 · tlo` and `a1 · thi` bound `z_1 t` inside one good arc `[L+1/9, L+8/9]` (`L < 12` is scanned, as in `Written.entryB`).
`landB_sound` feeds the hypothesis `hent` of `Delta5.Written.land_covered` (compiled).  The floor of the ledger is replaced by the scan
over `L < 12`; this loses nothing: `z_1 t ≤ 17/9 · 11/2 < 11`.
-/

open CoveringAtInfinity

namespace Delta5.P3

structure LandCell where
  a0 : ℚ
  a1 : ℚ
  c0 : ℚ
  c1 : ℚ
  list : ListId
  N : ℕ

def lM (N j : ℕ) (κ : ℤ) : ℚ := (j : ℚ) * (N : ℚ) + (κ : ℚ)
def lTlo (M c1 : ℚ) : ℚ := (M + 1 / 9) / c1
def lThi (M c0 : ℚ) : ℚ := (M + 8 / 9) / c0

/-- clock round `k ∈ {0,1}` and good arc `L < 12` for the hull `[a0 tlo, a1 thi]` -/
def lanB (a0 a1 tlo thi : ℚ) : Bool :=
  (([0, 1] : List ℕ).any fun k => decide (((k : ℚ) + 1 / 9 ≤ tlo ∧ thi ≤ (k : ℚ) + 8 / 9))) &&
    ((List.range 12).any fun L => decide (((L : ℚ) + 1 / 9 ≤ a0 * tlo ∧ a1 * thi ≤ (L : ℚ) + 8 / 9)))

def landEntryB (c : LandCell) (j : ℕ) (κ : ℤ) : Bool :=
  decide (0 ≤ lM c.N j κ) && lanB c.a0 c.a1 (lTlo (lM c.N j κ) c.c1) (lThi (lM c.N j κ) c.c0)

def landB (c : LandCell) : Bool :=
  decide (0 < c.c0 ∧ 0 ≤ c.a0) && (listOf c.list).all fun e => landEntryB c e.1 e.2

/-! ## the real-number core -/

theorem land_real {a0 a1 c0 c1 w0 w1 M u : ℝ} (hc0 : 0 < c0) (ha0 : 0 ≤ a0) (hM : 0 ≤ M)
    (h0 : a0 ≤ w0) (h1 : w0 ≤ a1) (h2 : c0 ≤ w1) (h3 : w1 ≤ c1)
    (hu1 : M + 1 / 9 ≤ u) (hu2 : u ≤ M + 8 / 9) :
    a0 * ((M + 1 / 9) / c1) ≤ u * (w0 / w1) ∧ u * (w0 / w1) ≤ a1 * ((M + 8 / 9) / c0) ∧
      (M + 1 / 9) / c1 ≤ u / w1 ∧ u / w1 ≤ (M + 8 / 9) / c0 := by
  have hw1 : 0 < w1 := lt_of_lt_of_le hc0 h2
  have hw1' : w1 ≠ 0 := hw1.ne'
  have hc1 : 0 < c1 := lt_of_lt_of_le hw1 h3
  have hw0 : 0 ≤ w0 := le_trans ha0 h0
  have hu0 : 0 ≤ u := by linarith
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = u / w1 := ⟨_, rfl⟩
  have hut : u = t * w1 := by rw [ht]; field_simp
  have ht0 : 0 ≤ t := by rw [ht]; exact div_nonneg hu0 hw1.le
  have hA : (M + 1 / 9) / c1 ≤ t := by
    rw [div_le_iff₀ hc1]
    have : t * w1 ≤ t * c1 := mul_le_mul_of_nonneg_left h3 ht0
    linarith
  have hB : t ≤ (M + 8 / 9) / c0 := by
    rw [le_div_iff₀ hc0]
    have : t * c0 ≤ t * w1 := mul_le_mul_of_nonneg_left h2 ht0
    linarith
  have hy : u * (w0 / w1) = t * w0 := by rw [ht]; ring
  have tlo0 : 0 ≤ (M + 1 / 9) / c1 := div_nonneg (by linarith) hc1.le
  have thi0 : 0 ≤ (M + 8 / 9) / c0 := div_nonneg (by linarith) hc0.le
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hy]
    have := mul_le_mul h0 hA tlo0 hw0
    linarith
  · rw [hy]
    have := mul_le_mul hB h1 hw0 thi0
    linarith
  · rw [← ht]; exact hA
  · rw [← ht]; exact hB

/-! ## rational facts to real facts -/

theorem lanB_sound {a0 a1 tlo thi : ℚ} (h : lanB a0 a1 tlo thi = true) :
    (∃ k : ℕ, k < 2 ∧ (k : ℚ) + 1 / 9 ≤ tlo ∧ thi ≤ (k : ℚ) + 8 / 9) ∧
      ∃ L : ℕ, L < 12 ∧ (L : ℚ) + 1 / 9 ≤ a0 * tlo ∧ a1 * thi ≤ (L : ℚ) + 8 / 9 := by
  unfold lanB at h
  simp only [Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨k, hk, hk'⟩, L, hL, hL'⟩ := h
  have hk2 : k < 2 := by simp at hk; omega
  have hL2 : L < 12 := by simpa using hL
  exact ⟨⟨k, hk2, hk'.1, hk'.2⟩, L, hL2, hL'.1, hL'.2⟩

theorem lM_cast (N j : ℕ) (κ : ℤ) : ((lM N j κ : ℚ) : ℝ) = (j : ℝ) * (N : ℝ) + (κ : ℝ) := by
  first
  | (unfold lM; push_cast; done)
  | (unfold lM; push_cast; ring)
  | simp [lM]

theorem lTlo_cast (M c1 : ℚ) : ((lTlo M c1 : ℚ) : ℝ) = (((M : ℚ) : ℝ) + 1 / 9) / (c1 : ℝ) := by
  first
  | (unfold lTlo; push_cast; done)
  | (unfold lTlo; push_cast; ring)
  | simp [lTlo]

theorem lThi_cast (M c0 : ℚ) : ((lThi M c0 : ℚ) : ℝ) = (((M : ℚ) : ℝ) + 8 / 9) / (c0 : ℝ) := by
  first
  | (unfold lThi; push_cast; done)
  | (unfold lThi; push_cast; ring)
  | simp [lThi]

/-- the entry `(j, κ)` of a passing LAND box lands, for every `w` of the box (the form of `land_covered`'s `hent`) -/
theorem land_entry_sound (c : LandCell) (j : ℕ) (κ : ℤ) (h : landEntryB c j κ = true)
    (hc0 : (0 : ℝ) < c.c0) (ha0 : (0 : ℝ) ≤ c.a0) (w0 w1 : ℝ)
    (h0 : (c.a0 : ℝ) ≤ w0) (h1 : w0 ≤ c.a1) (h2 : (c.c0 : ℝ) ≤ w1) (h3 : w1 ≤ c.c1) :
    ∃ (L : ℤ) (k : ℕ), k < 2 ∧ ∀ τ : ℝ, (κ : ℝ) + 1 / 9 ≤ τ → τ ≤ (κ : ℝ) + 8 / 9 →
      ((L : ℝ) + 1 / 9 ≤ (j : ℝ) * ((c.N : ℝ) * (w0 / w1)) + τ * (w0 / w1) ∧
        (j : ℝ) * ((c.N : ℝ) * (w0 / w1)) + τ * (w0 / w1) ≤ (L : ℝ) + 8 / 9) ∧
      ((k : ℝ) + 1 / 9) * w0 ≤ (j : ℝ) * ((c.N : ℝ) * (w0 / w1)) + τ * (w0 / w1) ∧
      (j : ℝ) * ((c.N : ℝ) * (w0 / w1)) + τ * (w0 / w1) ≤ ((k : ℝ) + 8 / 9) * w0 := by
  unfold landEntryB at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hM, hlan⟩ := h
  obtain ⟨⟨k, hk, hk1, hk2⟩, L, hL, hL1, hL2⟩ := lanB_sound hlan
  refine ⟨(L : ℤ), k, hk, fun τ t1 t2 => ?_⟩
  -- real versions of the rational facts
  have eM := lM_cast c.N j κ
  have eT := lTlo_cast (lM c.N j κ) c.c1
  have eH := lThi_cast (lM c.N j κ) c.c0
  have rM : (0 : ℝ) ≤ (j : ℝ) * (c.N : ℝ) + (κ : ℝ) := by
    have h' := (Rat.cast_le (K := ℝ)).2 hM
    rw [eM] at h'
    simpa using h'
  have rk1 : (k : ℝ) + 1 / 9 ≤ (((lM c.N j κ : ℚ) : ℝ) + 1 / 9) / (c.c1 : ℝ) := by
    have h' := (Rat.cast_le (K := ℝ)).2 hk1
    rw [eT] at h'
    push_cast at h'
    first | exact h' | linarith
  have rk2 : (((lM c.N j κ : ℚ) : ℝ) + 8 / 9) / (c.c0 : ℝ) ≤ (k : ℝ) + 8 / 9 := by
    have h' := (Rat.cast_le (K := ℝ)).2 hk2
    rw [eH] at h'
    push_cast at h'
    first | exact h' | linarith
  have rL1 : (L : ℝ) + 1 / 9 ≤ (c.a0 : ℝ) * ((((lM c.N j κ : ℚ) : ℝ) + 1 / 9) / (c.c1 : ℝ)) := by
    have h' := (Rat.cast_le (K := ℝ)).2 hL1
    rw [Rat.cast_mul, eT] at h'
    push_cast at h'
    first | exact h' | linarith
  have rL2 : (c.a1 : ℝ) * ((((lM c.N j κ : ℚ) : ℝ) + 8 / 9) / (c.c0 : ℝ)) ≤ (L : ℝ) + 8 / 9 := by
    have h' := (Rat.cast_le (K := ℝ)).2 hL2
    rw [Rat.cast_mul, eH] at h'
    push_cast at h'
    first | exact h' | linarith
  rw [eM] at rk1 rk2 rL1 rL2
  -- the point
  have hu1 : ((j : ℝ) * (c.N : ℝ) + (κ : ℝ)) + 1 / 9 ≤ (j : ℝ) * (c.N : ℝ) + τ := by linarith
  have hu2 : (j : ℝ) * (c.N : ℝ) + τ ≤ ((j : ℝ) * (c.N : ℝ) + (κ : ℝ)) + 8 / 9 := by linarith
  obtain ⟨b1, b2, b3, b4⟩ := land_real (a0 := (c.a0 : ℝ)) (a1 := (c.a1 : ℝ)) (c0 := (c.c0 : ℝ))
    (c1 := (c.c1 : ℝ)) (w0 := w0) (w1 := w1) (M := (j : ℝ) * (c.N : ℝ) + (κ : ℝ))
    (u := (j : ℝ) * (c.N : ℝ) + τ) hc0 ha0 rM h0 h1 h2 h3 hu1 hu2
  have ey : (j : ℝ) * ((c.N : ℝ) * (w0 / w1)) + τ * (w0 / w1) = ((j : ℝ) * (c.N : ℝ) + τ) * (w0 / w1) := by ring
  have hw0 : 0 ≤ w0 := le_trans ha0 h0
  have hL : (((L : ℤ) : ℝ)) = (L : ℝ) := Int.cast_natCast L
  rw [hL, ey]
  refine ⟨⟨by linarith, by linarith⟩, ?_, ?_⟩
  · have hq : (k : ℝ) + 1 / 9 ≤ ((j : ℝ) * (c.N : ℝ) + τ) / w1 := by linarith
    have := mul_le_mul_of_nonneg_right hq hw0
    have e2 : ((j : ℝ) * (c.N : ℝ) + τ) / w1 * w0 = ((j : ℝ) * (c.N : ℝ) + τ) * (w0 / w1) := by ring
    rw [e2] at this
    exact this
  · have hq : ((j : ℝ) * (c.N : ℝ) + τ) / w1 ≤ (k : ℝ) + 8 / 9 := by linarith
    have := mul_le_mul_of_nonneg_right hq hw0
    have e2 : ((j : ℝ) * (c.N : ℝ) + τ) / w1 * w0 = ((j : ℝ) * (c.N : ℝ) + τ) * (w0 / w1) := by ring
    rw [e2] at this
    exact this

/-- **soundness of a LAND box**: `landB c = true`, `St 6` of its list, `w` in the box. -/
theorem land_cell_covered (c : LandCell) (hc : landB c = true) (hSt : Delta5.K7.St 6 (listOf c.list))
    (w : Fin 7 → ℝ) (hm : Monotone w) (hw : ∀ i, 1 ≤ w i)
    (h0 : (c.a0 : ℝ) ≤ w 0) (h1 : w 0 ≤ c.a1) (h2 : (c.c0 : ℝ) ≤ w 1) (h3 : w 1 ≤ c.c1) :
    Covered 2 (delta 7) w := by
  unfold landB at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hc
  obtain ⟨⟨hc0, ha0⟩, hall⟩ := hc
  have hc0r : (0 : ℝ) < c.c0 := by exact_mod_cast hc0
  have ha0r : (0 : ℝ) ≤ c.a0 := by exact_mod_cast ha0
  refine Delta5.Written.land_covered (listOf c.list) hSt w hm hw c.N ?_
  intro e he
  exact land_entry_sound c e.1 e.2 (hall e he) hc0r ha0r (w 0) (w 1) h0 h1 h2 h3

end Delta5.P3
