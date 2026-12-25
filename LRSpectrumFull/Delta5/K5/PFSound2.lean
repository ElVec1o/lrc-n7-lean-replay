import LRSpectrumFull.Delta5.K5.PFSound

/-!
# K5.PFSound2: Lemma R (reflection), the core of Lemma C, and Lemmas C and Ry (LEAN_K5B, 2026-12-26)
-/

open CoveringAtInfinity

namespace Delta5.Plan.K5

open Delta5.N7K4 (Hit)

/-- Lemma R: reflection `X ↦ -X`, `τ ↦ -τ` -/
theorem refl_sound {D m : ℕ} {l : List Entry} (h : StD D m l) : StD D m (l.map fun e => (e.1, -e.2 - 1)) := by
  intro w hw X
  obtain ⟨e, he, τ, h1, h2, hg⟩ := h w hw (fun i => - X i)
  refine ⟨(e.1, -e.2-1), List.mem_map.2 ⟨e, he, rfl⟩, -τ, ?_, ?_, fun i => ?_⟩
  · push_cast; linarith
  · push_cast; linarith
  · have := hg i
    have eq : (e.1:ℝ) * (-X i) + τ * w i = -((e.1:ℝ) * X i + (-τ) * w i) := by ring
    rw [eq, nd_neg] at this
    exact this

/-- the effective list of a leaf: pinned pattern, reflected iff `r` -/
def leff (r : Bool) (l : List Entry) : List Entry := l.map fun e => (e.1, kap r e.2)

theorem leff_sound {r : Bool} {l : List Entry} (h : StD 9 4 l) : StD 9 4 (leff r l) := by
  cases r
  · have : leff false l = l := by simp [leff, kap]
    rw [this]; exact h
  · have : leff true l = l.map fun e => (e.1, -e.2 - 1) := by simp [leff, kap]
    rw [this]; exact refl_sound h

/-- the core of Lemma C: a lap `N` and a good window for every entry give a hit -/
theorem core (u : ℕ → ℝ) (h0 : u 0 = 1) (hc : 0 < u 3) (h34 : u 3 ≤ u 4) (h45 : u 4 ≤ u 5) (h56 : u 5 ≤ u 6)
    (h67 : u 6 ≤ u 7) (l : List Entry) (hSt : StD 9 4 l) (N : ℤ)
    (hG : ∀ e ∈ l, 0 ≤ (e.1:ℤ) * N + e.2 ∧
      GoodWin u ((((((e.1:ℤ) * N + e.2 : ℤ)) : ℝ) + 1/9) / u 3) ((((((e.1:ℤ) * N + e.2 : ℤ)) : ℝ) + 8/9) / u 3)) :
    Hit 9 u := by
  have hw : ∀ i : Fin 4, 1 ≤ u (i.1 + 4) / u 3 := by
    intro i
    have : u 3 ≤ u (i.1+4) := by fin_cases i <;> simp <;> linarith
    rw [le_div_iff₀ hc]; linarith
  obtain ⟨e, he, τ, h1, h2, hg⟩ := hSt (fun i => u (i.1+4) / u 3) hw (fun i => (N:ℝ) * (u (i.1+4)/u 3))
  obtain ⟨hM, hGW⟩ := hG e he
  push_cast at h1 h2 hg
  have hMr : (((e.1:ℤ) * N + e.2 : ℤ) : ℝ) = (e.1:ℝ) * N + e.2 := by push_cast; ring
  set t : ℝ := ((e.1:ℝ) * N + τ) / u 3 with ht
  have tlo : ((((e.1:ℤ) * N + e.2 : ℤ) : ℝ) + 1/9) / u 3 ≤ t := by
    rw [ht]; apply div_le_div_of_nonneg_right _ hc.le; rw [hMr]; linarith
  have thi : t ≤ ((((e.1:ℤ) * N + e.2 : ℤ) : ℝ) + 8/9) / u 3 := by
    rw [ht]; apply div_le_div_of_nonneg_right _ hc.le; rw [hMr]; linarith
  obtain ⟨hR, k1, k2⟩ := hGW t tlo thi
  have hv : t * u 3 = (e.1:ℝ) * N + τ := by rw [ht]; field_simp
  have hM' : (0:ℝ) ≤ (((e.1:ℤ) * N + e.2 : ℤ) : ℝ) := by exact_mod_cast hM
  have hpos : 0 < (e.1:ℝ) * N + τ := by rw [hMr] at hM'; linarith
  have hKt : t ∈ K (1 / (9:ℝ)) := by obtain ⟨k, -, a, b⟩ := hR; exact ⟨k, a, b⟩
  have top : ∀ j : Fin 4, t * u (j.1 + 4) ∈ K (1 / (9:ℝ)) := by
    intro j
    have e1 : t * u (j.1 + 4) = (e.1:ℝ) * ((N:ℝ) * (u (j.1+4) / u 3)) + τ * (u (j.1+4) / u 3) := by
      rw [ht]; field_simp
    have hw0 : 0 ≤ u (j.1+4) / u 3 := le_trans zero_le_one (hw j)
    apply mem_K_of_le_nd
    · rw [e1]
      have : (e.1:ℝ) * ((N:ℝ) * (u (j.1+4) / u 3)) + τ * (u (j.1+4) / u 3)
          = ((e.1:ℝ) * N + τ) * (u (j.1+4) / u 3) := by ring
      rw [this]; positivity
    · rw [e1]; exact hg j
  refine ⟨t, hR, fun i hi => ?_⟩
  by_cases a0 : i = 0
  · subst a0; rw [h0, mul_one]; exact hKt
  by_cases a1 : i = 1
  · subst a1; exact k1
  by_cases a2 : i = 2
  · subst a2; exact k2
  by_cases a3 : i = 3
  · subst a3
    have hk : (((((e.1:ℤ) * N + e.2 : ℤ)).toNat : ℕ) : ℝ) = (((e.1:ℤ) * N + e.2 : ℤ) : ℝ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hM]
    refine ⟨((e.1:ℤ) * N + e.2 : ℤ).toNat, ?_, ?_⟩
    · rw [hv, hk, hMr]; linarith
    · rw [hv, hk, hMr]; linarith
  · obtain ⟨j, rfl⟩ : ∃ j : Fin 4, i = j.1 + 4 := ⟨⟨i - 4, by omega⟩, by simp; omega⟩
    exact top j

/-- Lemma C -/
theorem cell_sound (b : Node) (c1 : Q) (l : List Entry) (r : Bool) (s : ℤ) (hb : WfNode b) (hSt : StD 9 4 l)
    (hc1 : b.c1 = some c1) (h : l.all (cellE b c1 r s) = true) : NodeSem b := by
  intro u hin
  have hin' := hin
  obtain ⟨u0, a1, a12, a23, a34, a45, a56, a67, -, -, -, -, a3lo, a3hi⟩ := hin'
  have hc : 0 < u 3 := by linarith
  have hcq1 : u 3 ≤ qv c1 := a3hi c1 hc1
  apply core u u0 hc a34 a45 a56 a67 (leff r l) (leff_sound hSt) s
  intro e' he'
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 he'
  have h1 := List.all_eq_true.1 h e he
  unfold cellE at h1
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
  obtain ⟨hM, hgok⟩ := h1
  refine ⟨hM, ?_⟩
  obtain ⟨hU, hV, hlo, hGW⟩ := gOK_good b _ _ hb hgok u hin
  have hM' : (0:ℝ) ≤ (((e.1:ℤ) * s + kap r e.2 : ℤ) : ℝ) := by exact_mod_cast hM
  have hk : ((((e.1:ℤ) * s + kap r e.2).toNat : ℕ) : ℝ) = (((e.1:ℤ) * s + kap r e.2 : ℤ) : ℝ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hM]
  set Mi : ℝ := (((e.1:ℤ) * s + kap r e.2 : ℤ) : ℝ) with hMi
  have hc1pos : 0 < c1.1 := by simp only at hU; omega
  have hc1pos2 : 0 < qv c1 := lt_of_lt_of_le hc hcq1
  have hc0pos : 0 < b.c0.1 := by simp only at hV; omega
  have hb0 : 0 < qv b.c0 := qv_pos hc0pos (hb.2.2.2.2.1)
  have hc1pos2' : (0:ℝ) < c1.1 := by exact_mod_cast hc1pos
  have hc1b : (0:ℝ) < c1.2 := by
    have := hb.2.2.2.2.2 c1 hc1; exact_mod_cast this
  have hb0b : (0:ℝ) < b.c0.2 := by exact_mod_cast hb.2.2.2.2.1
  have hb0a : (0:ℝ) < b.c0.1 := by exact_mod_cast hc0pos
  have eU : qv ((9 * ((e.1:ℤ) * s + kap r e.2).toNat + 1) * c1.2, 9 * c1.1) = (Mi + 1/9) / qv c1 := by
    unfold qv; push_cast; rw [hk]; field_simp
  have eV : qv ((9 * ((e.1:ℤ) * s + kap r e.2).toNat + 8) * b.c0.2, 9 * b.c0.1) = (Mi + 8/9) / qv b.c0 := by
    unfold qv; push_cast; rw [hk]; field_simp
  refine hGW.mono ?_ ?_
  · rw [eU]; exact div_le_div_of_nonneg_left (by linarith) hc hcq1
  · rw [eV]; exact div_le_div_of_nonneg_left (by linarith) hb0 a3lo

end Delta5.Plan.K5
