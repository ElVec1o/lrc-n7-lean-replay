import LRSpectrumFull.Delta5.New.A.Corner

/-!
# New.A.Leaves: the integer leaf checks of kind 10 (MW) and kind 11 (CORNER), K6_MWLEAF/LEAVES.md

Box (hier absolute mode): `x_i ∈ [lo i / 2^30, hi i / 2^30]`, `i = 0..4`, `x_0 = v_2 ≤ … ≤ x_4 = v_6` (sorted cone).
Times in units `2^-44`, products in units `2^-74`. Windows = laps `[M + 1/9, M + 8/9]`, `M ∈ L`.
All checks are `Bool` combinations of integer comparisons (no division); each has a soundness theorem against
`BoxSem L lo hi` (the box form of the U(6;L) statement, with the sorted-cone hypothesis `Monotone v`).
-/

open CoveringAtInfinity

namespace Delta5.New.A

/-- speed unit -/
def XU : ℤ := 2 ^ 30
/-- time unit -/
def TU : ℤ := 2 ^ 44
/-- product unit -/
def SC : ℤ := 2 ^ 74

/-- the U(6;L) statement on one box of the sorted cone (the `Sem` of the box frame). -/
def BoxSem (L : List ℤ) (lo hi : Fin 5 → ℤ) : Prop :=
  ∀ v : Fin 5 → ℝ, Monotone v → (∀ i, (lo i : ℝ) / 2 ^ 30 ≤ v i ∧ v i ≤ (hi i : ℝ) / 2 ^ 30) →
    ∃ M ∈ L, ∃ τ : ℝ, (M : ℝ) + 1 / 9 ≤ τ ∧ τ ≤ (M : ℝ) + 8 / 9 ∧ ∀ i, 1 / 9 ≤ nd (τ * v i)

/-! ## arc avoidance test -/

/-- the closed arc `[p, q]` (units `2^-74`) avoids every translate of the open gap `(ga, gb)`. -/
def arcOK (p q ga gb : ℤ) : Bool :=
  decide (p ≤ q) && (decide (gb - ga ≤ (p - ga) % SC) || decide ((p - ga) % SC + (q - p) = 0)) &&
    decide ((p - ga) % SC + (q - p) ≤ SC)

theorem arcOK_sound {p q ga gb : ℤ} (h : arcOK p q ga gb = true) (hw : gb - ga ≤ SC) (u : ℝ)
    (hu1 : (p : ℝ) / 2 ^ 74 ≤ u) (hu2 : u ≤ (q : ℝ) / 2 ^ 74) :
    Avoids u ((ga : ℝ) / 2 ^ 74) ((gb : ℝ) / 2 ^ 74) := by
  simp only [arcOK, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hpq, hcase⟩, hlen⟩ := h
  intro k hk
  have hSCi : SC = 2 ^ 74 := rfl
  set d := (p - ga) % SC with hd
  set m := (p - ga) / SC with hm
  have hdm : d + SC * m = p - ga := Int.emod_add_ediv _ _
  have hd0 : 0 ≤ d := Int.emod_nonneg _ (by rw [hSCi]; norm_num)
  have hdR : (d : ℝ) + 2 ^ 74 * m = p - ga := by
    have := congrArg (fun z : ℤ => (z : ℝ)) hdm; push_cast [hSCi] at this; linarith
  have hpos : (0 : ℝ) < 2 ^ 74 := by positivity
  have hu1' : (p : ℝ) ≤ u * 2 ^ 74 := by rwa [div_le_iff₀ hpos] at hu1
  have hu2' : u * 2 ^ 74 ≤ q := by rwa [le_div_iff₀ hpos] at hu2
  have hk1 : (ga : ℝ) + k * 2 ^ 74 < u * 2 ^ 74 := by
    have := hk.1
    have e : (ga : ℝ) / 2 ^ 74 + k = ((ga : ℝ) + k * 2 ^ 74) / 2 ^ 74 := by field_simp
    rw [e, div_lt_iff₀ hpos] at this; exact this
  have hk2 : u * 2 ^ 74 < (gb : ℝ) + k * 2 ^ 74 := by
    have := hk.2
    have e : (gb : ℝ) / 2 ^ 74 + k = ((gb : ℝ) + k * 2 ^ 74) / 2 ^ 74 := by field_simp
    rw [e, lt_div_iff₀ hpos] at this; exact this
  have hlenR : (d : ℝ) + (q - p) ≤ 2 ^ 74 := by
    have h' := hlen; rw [hSCi] at h'; exact_mod_cast h'
  have hwR : (gb : ℝ) - ga ≤ 2 ^ 74 := by
    have h' := hw; rw [hSCi] at h'; exact_mod_cast h'
  rcases hcase with hA | hB
  · have hAR : (gb : ℝ) - ga ≤ d := by exact_mod_cast hA
    rcases le_or_gt k m with hkm | hkm
    · have : (k : ℝ) ≤ m := by exact_mod_cast hkm
      linarith
    · have : (m : ℝ) + 1 ≤ k := by exact_mod_cast (show m + 1 ≤ k by omega)
      linarith
  · have hd' : d = 0 := by omega
    have hqp : q = p := by omega
    have hdR0 : (d : ℝ) = 0 := by exact_mod_cast hd'
    have hqpR : (q : ℝ) = p := by exact_mod_cast hqp
    have h1 : (k : ℝ) < m := by nlinarith
    have h2 : (m : ℝ) < k + 1 := by nlinarith
    have h1' : k < m := by exact_mod_cast h1
    have h2' : m < k + 1 := by exact_mod_cast h2
    omega

/-! ## kind 10: MW leaf -/

/-- the five arc data of the MW leaf: index 0 is the point 0, index `i ≥ 1` the drift arc of `e_i`. -/
def mwLo (lo hi : Fin 5 → ℤ) (i : Fin 5) : ℤ := if i = 0 then 0 else max 0 (lo i - hi 0)
def mwHi (lo hi : Fin 5 → ℤ) (i : Fin 5) : ℤ := if i = 0 then 0 else hi i - lo 0

/-- **kind 10 (MW) check.** Data `(M, s, sh, ga, gb)`. -/
def mwCheck (L : List ℤ) (lo hi : Fin 5 → ℤ) (M s sh ga gb : ℤ) : Bool :=
  decide (M ∈ L) && decide ((9 * M + 1) * TU ≤ 9 * s) && decide (9 * sh ≤ (9 * M + 8) * TU) &&
  decide (0 ≤ s) && decide (0 < lo 0) && decide (SC ≤ (sh - s) * lo 0) &&
  decide (0 < gb - ga) && decide (gb - ga ≤ SC) && decide (2 * SC ≤ 9 * (gb - ga)) &&
  arcOK (s * mwLo lo hi 0) (sh * mwHi lo hi 0) ga gb &&
  arcOK (s * mwLo lo hi 1) (sh * mwHi lo hi 1) ga gb &&
  arcOK (s * mwLo lo hi 2) (sh * mwHi lo hi 2) ga gb &&
  arcOK (s * mwLo lo hi 3) (sh * mwHi lo hi 3) ga gb &&
  arcOK (s * mwLo lo hi 4) (sh * mwHi lo hi 4) ga gb

lemma fin5_cases (P : Fin 5 → Prop) (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) : ∀ i, P i := by
  intro i; fin_cases i <;> assumption

/-- **Soundness of the MW leaf** (Theorem MW, box form). -/
theorem mwCheck_sound (L : List ℤ) (lo hi : Fin 5 → ℤ) (M s sh ga gb : ℤ)
    (h : mwCheck L lo hi M s sh ga gb = true) : BoxSem L lo hi := by
  simp only [mwCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM, hs1⟩, hs2⟩, hs0⟩, hlo0⟩, hwin⟩, hg0⟩, hg1⟩, hg2⟩, a0⟩, a1⟩, a2⟩, a3⟩, a4⟩ := h
  have harc : ∀ i, arcOK (s * mwLo lo hi i) (sh * mwHi lo hi i) ga gb = true :=
    fin5_cases _ a0 a1 a2 a3 a4
  intro v hv hbox
  have hSCi : SC = 2 ^ 74 := rfl
  have hTUi : TU = 2 ^ 44 := rfl
  have p30 : (0 : ℝ) < 2 ^ 30 := by positivity
  have p44 : (0 : ℝ) < 2 ^ 44 := by positivity
  -- real data
  set x0 : ℝ := (lo 0 : ℝ) / 2 ^ 30 with hx0
  have hlo0R : (0 : ℝ) < lo 0 := by exact_mod_cast hlo0
  have hx0pos : 0 < x0 := by positivity
  have hx : x0 ≤ v 0 := (hbox 0).1
  set sR : ℝ := (s : ℝ) / 2 ^ 44 with hsR
  set shR : ℝ := (sh : ℝ) / 2 ^ 44 with hshR
  have hsR0 : 0 ≤ sR := by have : (0 : ℝ) ≤ s := by exact_mod_cast hs0
                           positivity
  have hwinR : (2 : ℝ) ^ 74 ≤ ((sh : ℝ) - s) * lo 0 := by
    exact_mod_cast (by rw [hSCi] at hwin; exact hwin)
  have hsh : sR + 1 / x0 ≤ shR := by
    rw [hsR, hshR, hx0, one_div_div]
    rw [div_add_div _ _ (by positivity) hlo0R.ne', div_le_div_iff₀ (by positivity) p44]
    nlinarith
  set a : ℝ := (ga : ℝ) / 2 ^ 74
  set b : ℝ := (gb : ℝ) / 2 ^ 74
  have hab : 2 / 9 ≤ b - a := by
    have : (2 : ℝ) * 2 ^ 74 ≤ 9 * ((gb : ℝ) - ga) := by exact_mod_cast (by rw [hSCi] at hg2; exact hg2)
    simp only [a, b]; rw [← sub_div, le_div_iff₀ (by positivity)]; linarith
  -- offsets and their bounds
  let e : Fin 5 → ℝ := fun i => v i - v 0
  let loR : Fin 5 → ℝ := fun i => (mwLo lo hi i : ℝ) / 2 ^ 30
  let hiR : Fin 5 → ℝ := fun i => (mwHi lo hi i : ℝ) / 2 ^ 30
  have hloR : ∀ i, 0 ≤ loR i := by
    intro i; simp only [loR, mwLo]
    split_ifs
    · simp
    · have : (0 : ℝ) ≤ ((max 0 (lo i - hi 0) : ℤ) : ℝ) := by exact_mod_cast le_max_left _ _
      positivity
  have he : ∀ i, loR i ≤ e i ∧ e i ≤ hiR i := by
    intro i
    have hv0 : v 0 ≤ v i := hv (Fin.zero_le i)
    simp only [loR, hiR, e, mwLo, mwHi]
    split_ifs with hi0
    · subst hi0; simp
    · constructor
      · rcases max_choice 0 (lo i - hi 0) with hm | hm
        · rw [hm]; simp; linarith
        · rw [hm]; push_cast
          have := (hbox i).1; have := (hbox 0).2
          rw [sub_div]; linarith
      · push_cast
        have := (hbox i).2; have := (hbox 0).1
        rw [sub_div]; linarith
  have hP : ∀ i u, sR * loR i ≤ u → u ≤ shR * hiR i → Avoids u a b := by
    intro i u hu1 hu2
    refine arcOK_sound (harc i) hg1 u ?_ ?_
    · have e1 : sR * loR i = ((s * mwLo lo hi i : ℤ) : ℝ) / 2 ^ 74 := by
        simp only [sR, loR]; push_cast; field_simp
      rw [← e1]; exact hu1
    · have e1 : shR * hiR i = ((sh * mwHi lo hi i : ℤ) : ℝ) / 2 ^ 74 := by
        simp only [shR, hiR]; push_cast; field_simp
      rw [← e1]; exact hu2
  obtain ⟨t, ht1, ht2, ht3, ht4⟩ := mw_box (v 0) x0 sR shR a b hx0pos hx hsR0 hsh hab e loR hiR hloR he hP
  refine ⟨M, hM, t, ?_, ?_, fun i => ?_⟩
  · have : ((9 * M + 1) : ℝ) * 2 ^ 44 ≤ 9 * s := by exact_mod_cast (by rw [hTUi] at hs1; exact hs1)
    have : (M : ℝ) + 1 / 9 ≤ sR := by rw [hsR, le_div_iff₀ p44]; linarith
    linarith
  · have : (9 : ℝ) * sh ≤ ((9 * M + 8) : ℝ) * 2 ^ 44 := by exact_mod_cast (by rw [hTUi] at hs2; exact hs2)
    have : shR ≤ (M : ℝ) + 8 / 9 := by rw [hshR, div_le_iff₀ p44]; linarith
    linarith
  · have := ht4 i
    simp only [e] at this
    rwa [show v 0 + (v i - v 0) = v i by ring] at this

/-! ## kind 11: CORNER leaf -/

/-- **kind 11 (CORNER) check.** Data `M`. `El = max 0 (lo 4 - hi 0)`, `Eh = hi 4 - lo 0`, `xl = lo 0`. -/
def cornerCheck (L : List ℤ) (lo hi : Fin 5 → ℤ) (M : ℤ) : Bool :=
  decide (M ∈ L) && decide (9 * XU < 7 * lo 0) && decide (36 * (hi 4 - lo 0) < lo 0) &&
  decide (XU < 7 * max 0 (lo 4 - hi 0)) &&
  decide (lo 0 * XU ≤ max 0 (lo 4 - hi 0) * (7 * lo 0 - 54 * XU))

/-- **Soundness of the CORNER leaf** (Theorem CORNER). -/
theorem cornerCheck_sound (L : List ℤ) (lo hi : Fin 5 → ℤ) (M : ℤ)
    (h : cornerCheck L lo hi M = true) : BoxSem L lo hi := by
  simp only [cornerCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hM, h1⟩, h2⟩, h3⟩, h4⟩ := h
  intro v hv hbox
  have hXUi : XU = 2 ^ 30 := rfl
  rw [hXUi] at h1 h3 h4
  set El : ℤ := max 0 (lo 4 - hi 0) with hEl
  have hEl0 : (0 : ℝ) ≤ El := by exact_mod_cast le_max_left _ _
  have hEl1 : ((lo 4 : ℤ) : ℝ) - hi 0 ≤ El := by exact_mod_cast le_max_right _ _
  have h1R : (9 : ℝ) * 2 ^ 30 < 7 * lo 0 := by exact_mod_cast h1
  have h2R : (36 : ℝ) * (hi 4 - lo 0) < lo 0 := by exact_mod_cast h2
  have h3R : (2 : ℝ) ^ 30 < 7 * El := by exact_mod_cast h3
  have h4R : (lo 0 : ℝ) * 2 ^ 30 ≤ El * (7 * lo 0 - 54 * 2 ^ 30) := by exact_mod_cast h4
  have p30 : (0 : ℝ) < 2 ^ 30 := by positivity
  -- real quantities
  have hx := (hbox 0).1
  have hx' := (hbox 0).2
  have h4lo := (hbox 4).1
  have h4hi := (hbox 4).2
  have hv04 : v 0 ≤ v 4 := hv (Fin.zero_le 4)
  set xl : ℝ := (lo 0 : ℝ) / 2 ^ 30 with hxl
  set El' : ℝ := (El : ℝ) / 2 ^ 30 with hEl'
  have hxl1 : 9 / 7 < xl := by rw [hxl, lt_div_iff₀ p30]; linarith
  have hEl'1 : 1 / 7 < El' := by rw [hEl', lt_div_iff₀ p30]; linarith
  have hpoly : xl ≤ El' * (7 * xl - 54) := by
    have e : El' * (7 * xl - 54) - xl = (El * (7 * lo 0 - 54 * 2 ^ 30) - lo 0 * 2 ^ 30) / (2 ^ 30 * 2 ^ 30) := by
      rw [hEl', hxl]; field_simp
    have : 0 ≤ (El * (7 * lo 0 - 54 * 2 ^ 30) - lo 0 * 2 ^ 30) / ((2 : ℝ) ^ 30 * 2 ^ 30) :=
      div_nonneg (by linarith) (by positivity)
    linarith
  have h7 : 0 < 7 * xl - 54 := by
    by_contra hc; push_neg at hc
    have : El' * (7 * xl - 54) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) hc
    linarith
  have hE1 : El' ≤ v 4 - v 0 := by
    rcases max_choice 0 (lo 4 - hi 0) with hm | hm
    · have : (El : ℝ) = 0 := by rw [hEl, hm]; simp
      rw [hEl', this]; simp; linarith
    · have : (El : ℝ) = (lo 4 : ℝ) - hi 0 := by rw [hEl, hm]; push_cast; ring
      rw [hEl', this, sub_div]; linarith
  refine ⟨M, hM, corner_poly v hv M (by linarith) ?_ ?_⟩
  · have : 36 * (v 4 - v 0) ≤ 36 * (((hi 4 : ℝ) - lo 0) / 2 ^ 30) := by rw [sub_div]; linarith
    have : 36 * (((hi 4 : ℝ) - lo 0) / 2 ^ 30) < xl := by
      rw [hxl, mul_div_assoc', div_lt_div_iff_of_pos_right p30]; exact h2R
    linarith
  · have hA : El' * (7 * v 0 - 54) ≤ (v 4 - v 0) * (7 * v 0 - 54) :=
      mul_le_mul_of_nonneg_right hE1 (by linarith)
    have hB : 0 ≤ (7 * El' - 1) * (v 0 - xl) := mul_nonneg (by linarith) (by linarith)
    nlinarith

end Delta5.New.A
