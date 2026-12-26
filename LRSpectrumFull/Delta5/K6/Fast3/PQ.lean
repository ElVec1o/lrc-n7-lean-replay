import LRSpectrumFull.Delta5.K6.Fast3.L5

/-!
# Delta5.K6.Fast3.PQ: leaves P and Q (PF cell, PF ray with an St(5) pattern) (LEAN_K6PQ, 2026-12-26)

Both leaves are the K5 lemmas C and Ry (`K5.PFSound2/3`, `core`, `cell_sound`, `ray_sound`) transplanted to the
K = 6 frame: two tracked speeds `z 0, z 1` in boxes, base `x = z 2`, the five speeds `z 2, …, z 6` handled by a
five-runner phase statement.  The St(5) statement is an EXPLICIT HYPOTHESIS:

* `StL l` : body-identical to `Delta5.Plan.K5.StD 9 4 l` (level 1/9, four runners besides the base);
* `TblOK tbl := ∀ l ∈ tbl, StL l`.

The leaf soundness theorems take `StL l` for the one table line they use.  The walker `nFrameH tbl` has meaning
`TblOK tbl → KSem (toK s)`, so every chunk theorem built from it is conditional on `TblOK tbl` and the checks
themselves (`chunkChk6 tbl c = true`) mention no proof.

Tags: 13 = P, 14 = Q.  Payload: a pool slice (`poolGet`) of 32-bit lanes (`ln`):
* P: `[li, r, sz]` : table line `li`, reflected iff `r = 1`, shift `s = sz - 4096`; laps `M_e = d_e s + kap r κ_e`;
* Q: `[li, tn, td]`: zero-pattern line `li`, `T0 = tn / td`.
-/

open CoveringAtInfinity Delta5.Plan.All Delta5.K6 Delta5.K6.Fast Delta5.K6.Fast2

namespace Delta5.K6.Fast3

abbrev Ent := ℕ × ℤ

/-- the St(5) statement at level `1/9` (body identical to `Delta5.Plan.K5.StD 9 4`): for all `w_i ≥ 1` and phases
`X_i` some table entry `(j, κ)` has a phase `τ ∈ [κ + 1/9, κ + 8/9]` good for all four runners. -/
def StL (l : List Ent) : Prop :=
  ∀ w : Fin 4 → ℝ, (∀ i, 1 ≤ w i) → ∀ X : Fin 4 → ℝ,
    ∃ e ∈ l, ∃ τ : ℝ, (e.2 : ℝ) + 1 / 9 ≤ τ ∧ τ ≤ (e.2 : ℝ) + 8 / 9 ∧
      ∀ i, 1 / 9 ≤ nd ((e.1 : ℝ) * X i + τ * w i)

/-- the hypothesis: every line of the table is a true St(5) statement -/
def TblOK (tbl : List (List Ent)) : Prop := ∀ l ∈ tbl, StL l

def kapL (r : Bool) (κ : ℤ) : ℤ := cond r (-κ - 1) κ

def leffL (r : Bool) (l : List Ent) : List Ent := l.map fun e => (e.1, kapL r e.2)

theorem stL_refl {l : List Ent} (h : StL l) : StL (l.map fun e => (e.1, -e.2 - 1)) := by
  intro w hw X
  obtain ⟨e, he, τ, h1, h2, hg⟩ := h w hw (fun i => - X i)
  refine ⟨(e.1, -e.2 - 1), List.mem_map.2 ⟨e, he, rfl⟩, -τ, ?_, ?_, fun i => ?_⟩
  · push_cast; linarith
  · push_cast; linarith
  · have := hg i
    have eq : (e.1 : ℝ) * (-X i) + τ * w i = -((e.1 : ℝ) * X i + (-τ) * w i) := by ring
    rw [eq, nd_neg] at this
    exact this

theorem stL_leff {r : Bool} {l : List Ent} (h : StL l) : StL (leffL r l) := by
  cases r
  · have : leffL false l = l := by simp [leffL, kapL]
    rw [this]; exact h
  · have : leffL true l = l.map fun e => (e.1, -e.2 - 1) := by simp [leffL, kapL]
    rw [this]; exact stL_refl h

/-- the core: a lap `N` of the base runner and a good window for every table entry give a hit -/
theorem core6 (z : ℕ → ℝ) (hz : Monotone z) (hx : 0 < z 2) (l : List Ent) (hSt : StL l) (N : ℤ)
    (hG : ∀ e ∈ l, 0 ≤ (e.1 : ℤ) * N + e.2 ∧
      ∀ t : ℝ, ((((e.1 : ℤ) * N + e.2 : ℤ) : ℝ) + 1 / 9) / z 2 ≤ t →
        t ≤ ((((e.1 : ℤ) * N + e.2 : ℤ) : ℝ) + 8 / 9) / z 2 →
        InR t ∧ ∀ j, j < 2 → 1 / 9 ≤ nd (t * z j)) :
    Lonely z := by
  have hx0 : z 2 ≠ 0 := hx.ne'
  have hw : ∀ i : Fin 4, 1 ≤ z (i.1 + 3) / z 2 := by
    intro i
    rw [le_div_iff₀ hx]
    have := hz (show 2 ≤ i.1 + 3 by omega)
    linarith
  obtain ⟨e, he, τ, h1, h2, hg⟩ := hSt (fun i => z (i.1 + 3) / z 2) hw (fun i => (N : ℝ) * (z (i.1 + 3) / z 2))
  obtain ⟨-, hGW⟩ := hG e he
  have hMr : (((e.1 : ℤ) * N + e.2 : ℤ) : ℝ) = (e.1 : ℝ) * N + e.2 := by push_cast; ring
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = ((e.1 : ℝ) * N + τ) / z 2 := ⟨_, rfl⟩
  have tlo : ((((e.1 : ℤ) * N + e.2 : ℤ) : ℝ) + 1 / 9) / z 2 ≤ t := by
    rw [ht]; apply div_le_div_of_nonneg_right _ hx.le; rw [hMr]; linarith
  have thi : t ≤ ((((e.1 : ℤ) * N + e.2 : ℤ) : ℝ) + 8 / 9) / z 2 := by
    rw [ht]; apply div_le_div_of_nonneg_right _ hx.le; rw [hMr]; linarith
  obtain ⟨hR, k01⟩ := hGW t tlo thi
  have hv : t * z 2 = (e.1 : ℝ) * N + τ := by rw [ht]; field_simp
  refine ⟨t, hR, fun j hj => ?_⟩
  by_cases a0 : j < 2
  · exact k01 j a0
  by_cases a2 : j = 2
  · subst a2
    apply nd_of_good (k := (e.1 : ℤ) * N + e.2)
    · rw [hv, hMr]; linarith
    · rw [hv, hMr]; linarith
  · obtain ⟨i, rfl⟩ : ∃ i : Fin 4, j = i.1 + 3 := ⟨⟨j - 3, by omega⟩, by simp; omega⟩
    have e1 : t * z (i.1 + 3) = (e.1 : ℝ) * ((N : ℝ) * (z (i.1 + 3) / z 2)) + τ * (z (i.1 + 3) / z 2) := by
      rw [ht]; field_simp
    rw [e1]
    exact hg i

/-! ## one lap of the base runner: window test in natural coordinates -/

lemma lapWin {bs : List (ℕ × ℕ)} {z : ℕ → ℝ} (hz : Monotone z) (hpos : ∀ i, 0 ≤ z i)
    (hB : InB z 0 (bs.map bq)) {c0 c1 : ℕ} (hlo : (tq (cc0N bs c0) : ℝ) ≤ z bs.length)
    (hq : z bs.length ≤ (tq c1 : ℝ)) (mm : ℕ)
    (hw : winOKN bs ((9 * mm + 1) * SC) (9 * c1) ((9 * mm + 8) * SC) (9 * cc0N bs c0) = true) :
    ∀ t : ℝ, ((mm : ℝ) + 1 / 9) / z bs.length ≤ t → t ≤ ((mm : ℝ) + 8 / 9) / z bs.length →
      InR t ∧ ∀ j, j < bs.length → 1 / 9 ≤ nd (t * z j) := by
  intro t h1 h2
  obtain ⟨hb1, hd1, -⟩ := winOKN_le hw
  have hwi := winOKN_imp hw
  have hS := SC_posQ
  have hSR : (0 : ℝ) < (SC : ℝ) := by exact_mod_cast SC_pos
  have hc0 : 0 < cc0N bs c0 := by omega
  have hc1 : 0 < c1 := by omega
  have hc0R : (0 : ℝ) < (cc0N bs c0 : ℝ) := by exact_mod_cast hc0
  have hc1R : (0 : ℝ) < (c1 : ℝ) := by exact_mod_cast hc1
  simp only [tq] at hlo hq
  push_cast at hlo hq
  have hx : 0 < z bs.length := lt_of_lt_of_le (by positivity) hlo
  have hmm : (0 : ℝ) ≤ mm := Nat.cast_nonneg mm
  have hu : ((((9 * mm + 1) * SC : ℕ) : ℚ) / ((9 * c1 : ℕ) : ℚ) : ℚ) ≤ ((((mm : ℝ) + 1 / 9) / z bs.length : ℝ)) := by
    push_cast
    rw [div_le_div_iff₀ (by positivity) hx]
    have hq' : z bs.length * SC ≤ c1 := by
      have := (le_div_iff₀ hSR).1 hq; linarith
    nlinarith [mul_le_mul_of_nonneg_left hq' (by positivity : (0 : ℝ) ≤ 9 * mm + 1)]
  have hv : (((mm : ℝ) + 8 / 9) / z bs.length : ℝ) ≤ ((((9 * mm + 8) * SC : ℕ) : ℚ) / ((9 * cc0N bs c0 : ℕ) : ℚ) : ℚ) := by
    push_cast
    rw [div_le_div_iff₀ hx (by positivity)]
    have hlo' : (cc0N bs c0 : ℝ) ≤ z bs.length * SC := by
      have := (div_le_iff₀ hSR).1 hlo; linarith
    nlinarith [mul_le_mul_of_nonneg_left hlo' (by positivity : (0 : ℝ) ≤ 9 * mm + 8)]
  have hw' := winOK_sound hwi hz hpos hB t (le_trans hu h1) (le_trans h2 hv)
  simpa using hw'

/-! ## leaf P -/

def lapOKN (bs : List (ℕ × ℕ)) (c0 c1 : ℕ) (M : ℤ) : Bool :=
  decide (0 ≤ M) && winOKN bs ((9 * M.toNat + 1) * SC) (9 * c1) ((9 * M.toNat + 8) * SC) (9 * cc0N bs c0)

def pCheckL (bs : List (ℕ × ℕ)) (b : NBase) (l : List Ent) (r : Bool) (s : ℤ) : Bool :=
  Nat.beq bs.length 2 &&
    (match b with
     | .bd c0 c1 => l.all (fun e => lapOKN bs c0 c1 ((e.1 : ℤ) * s + kapL r e.2))
     | _ => false)

theorem pCheckL_sound (bs : List (ℕ × ℕ)) (b : NBase) (l : List Ent) (r : Bool) (s : ℤ) (hSt : StL l)
    (h : pCheckL bs b l r s = true) : NodeSem (bs.map bq) (toBase b) := by
  intro z hz hpos hB hbz
  cases b with
  | no => simp [pCheckL] at h
  | ub _ => simp [pCheckL] at h
  | bd c0 c1 =>
    simp only [pCheckL, Bool.and_eq_true] at h
    obtain ⟨hlen, hall⟩ := h
    have hlen' : bs.length = 2 := Nat.eq_of_beq_eq_true hlen
    have hlen2 : (bs.map bq).length = 2 := by simp [hlen']
    have hbz' : (tq c0 : ℝ) ≤ z 2 ∧ z 2 ≤ (tq c1 : ℝ) := by
      have := hbz; simp only [toBase, Base.ok, hlen2] at this; exact this
    have hlo0 : ((cc0 (bs.map bq) (tq c0) : ℚ) : ℝ) ≤ z (bs.map bq).length := by
      simp only [cc0]; push_cast; exact max_le (by rw [hlen2]; exact hbz'.1) (lastLo0_le hz hpos hB)
    rw [cc0_map, hlen2] at hlo0
    have hlo : (tq (cc0N bs c0) : ℝ) ≤ z bs.length := by rw [hlen']; exact hlo0
    have hq : z bs.length ≤ (tq c1 : ℝ) := by rw [hlen']; exact hbz'.2
    -- positivity of the base from the first entry
    obtain ⟨e0, he0, -⟩ := hSt (fun _ => 1) (fun _ => le_rfl) (fun _ => 0)
    have h0 := List.all_eq_true.1 hall e0 he0
    simp only [lapOKN, Bool.and_eq_true, decide_eq_true_eq] at h0
    obtain ⟨-, h0w⟩ := h0
    obtain ⟨-, hd1, -⟩ := winOKN_le h0w
    have hc0 : 0 < cc0N bs c0 := by omega
    have hcpos : (0 : ℝ) < (tq (cc0N bs c0) : ℝ) := by exact_mod_cast tq_pos hc0
    have hx : 0 < z 2 := lt_of_lt_of_le hcpos (by rw [← hlen']; exact hlo)
    apply core6 z hz hx (leffL r l) (stL_leff hSt) s
    intro e' he'
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 he'
    have h1 := List.all_eq_true.1 hall e he
    simp only [lapOKN, Bool.and_eq_true, decide_eq_true_eq] at h1
    obtain ⟨hM, hwin⟩ := h1
    refine ⟨hM, ?_⟩
    have hk : (((((e.1 : ℤ) * s + kapL r e.2)).toNat : ℕ) : ℝ) = ((((e.1 : ℤ) * s + kapL r e.2) : ℤ) : ℝ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hM]
    have := lapWin hz hpos hB hlo hq _ hwin
    rw [hk] at this
    rw [hlen'] at this
    intro t ht1 ht2
    have key := this t (by simpa [leffL] using ht1) (by simpa [leffL] using ht2)
    exact ⟨key.1, fun j hj => key.2 j (by omega)⟩

/-! ## leaf Q -/

lemma qWin {bs : List (ℕ × ℕ)} {z : ℕ → ℝ} (hz : Monotone z) (hpos : ∀ i, 0 ≤ z i)
    (hB : InB z 0 (bs.map bq)) (c0 tn td j : ℕ)
    (hw : winOKN bs (j * tn) td (j * tn * (9 * cc0N bs c0) + (9 * j + 8) * SC * td) (td * (9 * cc0N bs c0)) = true) :
    ∀ t : ℝ, (j : ℝ) * ((tn : ℝ) / td) ≤ t →
      t ≤ (j : ℝ) * ((tn : ℝ) / td) + (9 * (j : ℝ) + 8) / (9 * (tq (cc0N bs c0) : ℝ)) →
      InR t ∧ ∀ i, i < bs.length → 1 / 9 ≤ nd (t * z i) := by
  intro t h1 h2
  obtain ⟨hb1, hd1, -⟩ := winOKN_le hw
  have hwi := winOKN_imp hw
  have hS := SC_posQ
  have hSR : (0 : ℝ) < (SC : ℝ) := by exact_mod_cast SC_pos
  have hc0 : 0 < cc0N bs c0 := by
    rcases Nat.eq_zero_or_pos (cc0N bs c0) with h | h
    · rw [h] at hd1; simp at hd1
    · exact h
  have hc0R : (0 : ℝ) < (cc0N bs c0 : ℝ) := by exact_mod_cast hc0
  have htd : (0 : ℝ) < (td : ℝ) := by exact_mod_cast hb1
  have hu : (((((j * tn : ℕ) : ℚ) / (td : ℚ) : ℚ)) : ℝ) = (j : ℝ) * ((tn : ℝ) / td) := by
    push_cast; ring
  have hv : ((((((j * tn * (9 * cc0N bs c0) + (9 * j + 8) * SC * td : ℕ) : ℚ)) /
      ((td * (9 * cc0N bs c0) : ℕ) : ℚ) : ℚ)) : ℝ) =
      (j : ℝ) * ((tn : ℝ) / td) + (9 * (j : ℝ) + 8) / (9 * (tq (cc0N bs c0) : ℝ)) := by
    unfold tq
    push_cast
    field_simp
  have hw' := winOK_sound hwi hz hpos hB t (by rw [hu]; exact h1) (by rw [hv]; exact h2)
  simpa using hw'

def qWinN (bs : List (ℕ × ℕ)) (c0 tn td : ℕ) (e : Ent) : Bool :=
  decide (e.2 = 0) &&
    winOKN bs (e.1 * tn) td (e.1 * tn * (9 * cc0N bs c0) + (9 * e.1 + 8) * SC * td) (td * (9 * cc0N bs c0))

def qCheckL (bs : List (ℕ × ℕ)) (b : NBase) (l : List Ent) (tn td : ℕ) : Bool :=
  Nat.beq bs.length 2 &&
    (match b with
     | .ub c0 => l.all (qWinN bs c0 tn td)
     | _ => false)

theorem qCheckL_sound (bs : List (ℕ × ℕ)) (b : NBase) (l : List Ent) (tn td : ℕ) (hSt : StL l)
    (h : qCheckL bs b l tn td = true) : NodeSem (bs.map bq) (toBase b) := by
  intro z hz hpos hB hbz
  cases b with
  | no => simp [qCheckL] at h
  | bd _ _ => simp [qCheckL] at h
  | ub c0 =>
    simp only [qCheckL, Bool.and_eq_true] at h
    obtain ⟨hlen, hall⟩ := h
    have hlen' : bs.length = 2 := Nat.eq_of_beq_eq_true hlen
    have hlen2 : (bs.map bq).length = 2 := by simp [hlen']
    have hbz' : (tq c0 : ℝ) ≤ z 2 := by
      have := hbz; simp only [toBase, Base.ok, hlen2] at this; exact this
    have hlo0 : ((cc0 (bs.map bq) (tq c0) : ℚ) : ℝ) ≤ z (bs.map bq).length := by
      simp only [cc0]; push_cast; exact max_le (by rw [hlen2]; exact hbz') (lastLo0_le hz hpos hB)
    rw [cc0_map, hlen2] at hlo0
    obtain ⟨e0, he0, -⟩ := hSt (fun _ => 1) (fun _ => le_rfl) (fun _ => 0)
    have h0 := List.all_eq_true.1 hall e0 he0
    simp only [qWinN, Bool.and_eq_true, decide_eq_true_eq] at h0
    obtain ⟨-, h0w⟩ := h0
    obtain ⟨htd0, hd1, -⟩ := winOKN_le h0w
    have hc0 : 0 < cc0N bs c0 := by
      rcases Nat.eq_zero_or_pos (cc0N bs c0) with h | h
      · rw [h] at hd1; simp at hd1
      · exact h
    have hcpos : (0 : ℝ) < (tq (cc0N bs c0) : ℝ) := by exact_mod_cast tq_pos hc0
    have hx : 0 < z 2 := lt_of_lt_of_le hcpos hlo0
    have htd : (0 : ℝ) < (td : ℝ) := by exact_mod_cast htd0
    obtain ⟨N, hN⟩ : ∃ N : ℤ, N = ⌈z 2 * ((tn : ℝ) / td)⌉ := ⟨_, rfl⟩
    have hT0 : (0 : ℝ) ≤ (tn : ℝ) / td := by positivity
    have hN1 : z 2 * ((tn : ℝ) / td) ≤ N := by rw [hN]; exact Int.le_ceil _
    have hN2 : (N : ℝ) < z 2 * ((tn : ℝ) / td) + 1 := by rw [hN]; exact Int.ceil_lt_add_one _
    have hN0 : 0 ≤ N := by rw [hN]; exact Int.ceil_nonneg (by positivity)
    apply core6 z hz hx l hSt N
    intro e he
    have h1 := List.all_eq_true.1 hall e he
    simp only [qWinN, Bool.and_eq_true, decide_eq_true_eq] at h1
    obtain ⟨he2, hwin⟩ := h1
    have he1 : (0 : ℝ) ≤ (e.1 : ℝ) := Nat.cast_nonneg _
    have hMr : (((e.1 : ℤ) * N + e.2 : ℤ) : ℝ) = (e.1 : ℝ) * N := by rw [he2]; push_cast; ring
    refine ⟨?_, ?_⟩
    · rw [he2]; have : (0 : ℤ) ≤ (e.1 : ℤ) := by positivity
      nlinarith
    · intro t ht1 ht2
      rw [hMr] at ht1 ht2
      have hlo1 : (e.1 : ℝ) * ((tn : ℝ) / td) ≤ t := by
        refine le_trans ?_ ht1
        rw [le_div_iff₀ hx]
        nlinarith [mul_le_mul_of_nonneg_left hN1 he1]
      have hup : (((e.1 : ℝ) * N + 8 / 9) / z 2) ≤
          (e.1 : ℝ) * ((tn : ℝ) / td) + (9 * (e.1 : ℝ) + 8) / (9 * (tq (cc0N bs c0) : ℝ)) := by
        rw [div_le_iff₀ hx]
        have k : (9 * (e.1 : ℝ) + 8) / 9 ≤ (9 * (e.1 : ℝ) + 8) / (9 * (tq (cc0N bs c0) : ℝ)) * z 2 := by
          rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
          have : (0 : ℝ) ≤ 9 * (e.1 : ℝ) + 8 := by positivity
          nlinarith [mul_le_mul_of_nonneg_left hlo0 this]
        nlinarith [mul_le_mul_of_nonneg_left hN2.le he1]
      have key := qWin hz hpos hB c0 tn td e.1 hwin t hlo1 (le_trans ht2 hup)
      rw [hlen'] at key
      exact ⟨key.1, fun j hj => key.2 j hj⟩

end Delta5.K6.Fast3

#print axioms Delta5.K6.Fast3.core6
#print axioms Delta5.K6.Fast3.pCheckL_sound
#print axioms Delta5.K6.Fast3.qCheckL_sound
