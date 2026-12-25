import LRSpectrumFull.Delta5.K5.PFSound2

/-!
# K5.PFSound3: Lemma Ry (ray leaf) (LEAN_K5B, 2026-12-26)
-/

open CoveringAtInfinity

namespace Delta5.Plan.K5

open Delta5.N7K4 (Hit)

lemma toNat_cast_of_qv (X : ℤ) (d : ℕ) (h : 1 / 9 ≤ qv (X.toNat, d)) : ((X.toNat : ℕ) : ℝ) = (X : ℝ) := by
  have hX : 0 < X := by
    by_contra hX
    push Not at hX
    have : X.toNat = 0 := Int.toNat_of_nonpos hX
    unfold qv at h
    simp only [this] at h
    norm_num at h
  rw [← Int.cast_natCast, Int.toNat_of_nonneg hX.le]

/-- Lemma Ry -/
theorem ray_sound (b : Node) (l : List Entry) (r : Bool) (tn td : ℕ) (hb : WfNode b) (hSt : StD 9 4 l)
    (hc1 : b.c1 = none) (htd : 0 < td) (h : l.all (rayE b r tn td) = true) : NodeSem b := by
  intro u hin
  have hin2 := hin
  obtain ⟨u0, a1, a12, a23, a34, a45, a56, a67, -, -, -, -, a3lo, -⟩ := hin2
  have hc : 0 < u 3 := by linarith
  obtain ⟨e0, he0, -⟩ := hSt (fun _ => 1) (fun _ => le_rfl) (fun _ => 0)
  have h0 := List.all_eq_true.1 h e0 he0
  unfold rayE at h0
  obtain ⟨hU0, -, -, -⟩ := gOK_good b _ _ hb h0 u hin
  have hc0pos : 0 < b.c0.1 := by
    simp only at hU0
    exact Nat.pos_of_ne_zero (fun hz => by simp [hz] at hU0)
  have hc0a : (0:ℝ) < b.c0.1 := by exact_mod_cast hc0pos
  have hc0b : (0:ℝ) < b.c0.2 := by exact_mod_cast hb.2.2.2.2.1
  have htdr : (0:ℝ) < td := by exact_mod_cast htd
  have hρ : 1 ≤ (b.c0.2 / b.c0.1 : ℝ) * u 3 := by
    have h1 : (b.c0.1 : ℝ) / b.c0.2 ≤ u 3 := a3lo
    have h2 : (b.c0.2 / b.c0.1 : ℝ) * (b.c0.1 / b.c0.2) = 1 := by field_simp
    calc (1:ℝ) = (b.c0.2 / b.c0.1 : ℝ) * (b.c0.1 / b.c0.2) := h2.symm
      _ ≤ (b.c0.2 / b.c0.1 : ℝ) * u 3 := by gcongr
  have hT0 : (0:ℝ) ≤ (tn:ℝ) / td := by positivity
  set Nn : ℕ := ⌈(tn:ℝ) / td * u 3⌉₊ with hNn
  have hN1 : (tn:ℝ) / td * u 3 ≤ Nn := Nat.le_ceil _
  have hN2 : (Nn:ℝ) < (tn:ℝ) / td * u 3 + 1 := Nat.ceil_lt_add_one (by positivity)
  apply core u u0 hc a34 a45 a56 a67 (leff r l) (leff_sound hSt) (Nn : ℤ)
  intro e' he'
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 he'
  have h1 := List.all_eq_true.1 h e he
  unfold rayE at h1
  obtain ⟨hU2, hV2, hlo, hGW⟩ := gOK_good b _ _ hb h1 u hin
  set κ : ℤ := kap r e.2 with hκ
  have hA0 : (0:ℝ) ≤ (((-(9 * κ + 1)).toNat : ℕ) : ℝ) := Nat.cast_nonneg _
  have hAge : -(9 * (κ:ℝ) + 1) ≤ (((-(9 * κ + 1)).toNat : ℕ) : ℝ) := by
    have := Int.self_le_toNat (-(9 * κ + 1))
    have h2 : ((-(9 * κ + 1) : ℤ) : ℝ) ≤ (((-(9 * κ + 1)).toNat : ℕ) : ℝ) := by
      rw [← Int.cast_natCast]; exact_mod_cast this
    push_cast at h2; linarith
  have hB0 : (0:ℝ) ≤ (((9 * κ + 8).toNat : ℕ) : ℝ) := Nat.cast_nonneg _
  have hBge : 9 * (κ:ℝ) + 8 ≤ (((9 * κ + 8).toNat : ℕ) : ℝ) := by
    have := Int.self_le_toNat (9 * κ + 8)
    have h2 : ((9 * κ + 8 : ℤ) : ℝ) ≤ (((9 * κ + 8).toNat : ℕ) : ℝ) := by
      rw [← Int.cast_natCast]; exact_mod_cast this
    push_cast at h2; linarith
  have hcast := toNat_cast_of_qv _ _ hlo
  set A : ℝ := (((-(9 * κ + 1)).toNat : ℕ) : ℝ) with hAdef
  set B : ℝ := (((9 * κ + 8).toNat : ℕ) : ℝ) with hBdef
  have hj : (0:ℝ) ≤ (e.1:ℝ) := Nat.cast_nonneg _
  set T0 : ℝ := (tn:ℝ) / td with hT0def
  set ρ0 : ℝ := (b.c0.2 : ℝ) / b.c0.1 with hρ0
  have hρ0c : 1 ≤ ρ0 * u 3 := hρ
  have eU : qv ((9 * (e.1:ℤ) * tn * b.c0.1 - (((-(9 * κ + 1)).toNat : ℕ) : ℤ) * td * b.c0.2).toNat, 9 * td * b.c0.1)
      = (e.1:ℝ) * T0 - (A / 9) * ρ0 := by
    unfold qv
    rw [hcast]
    push_cast
    rw [hT0def, hρ0, hAdef]
    field_simp
  have eV : qv (9 * e.1 * (tn * b.c0.1 + b.c0.2 * td) + ((9 * κ + 8).toNat) * td * b.c0.2, 9 * td * b.c0.1)
      = (e.1:ℝ) * (T0 + ρ0) + (B / 9) * ρ0 := by
    unfold qv
    push_cast
    rw [hT0def, hρ0, hBdef]
    field_simp
  rw [eU] at hlo hGW
  rw [eV] at hGW
  have hlow : (e.1:ℝ) * T0 - (A / 9) * ρ0 ≤ (((((e.1:ℤ) * (Nn:ℤ) + κ : ℤ)) : ℝ) + 1/9) / u 3 := by
    rw [le_div_iff₀ hc]
    push_cast
    have e1 : (e.1:ℝ) * (T0 * u 3) ≤ (e.1:ℝ) * Nn := mul_le_mul_of_nonneg_left hN1 hj
    have e2 : A / 9 ≤ (A / 9) * (ρ0 * u 3) := le_mul_of_one_le_right (by linarith) hρ0c
    nlinarith
  have hMnn : 0 ≤ (e.1:ℤ) * (Nn:ℤ) + κ := by
    by_contra hneg
    push Not at hneg
    have : ((e.1:ℤ) * (Nn:ℤ) + κ : ℤ) ≤ -1 := by omega
    have hr : ((((e.1:ℤ) * (Nn:ℤ) + κ : ℤ)) : ℝ) ≤ -1 := by exact_mod_cast this
    have h9 : (1:ℝ)/9 ≤ (((((e.1:ℤ) * (Nn:ℤ) + κ : ℤ)) : ℝ) + 1/9) / u 3 := le_trans hlo hlow
    have h10 : ((((e.1:ℤ) * (Nn:ℤ) + κ : ℤ)) : ℝ) + 1/9 < 0 := by linarith
    have h11 : (((((e.1:ℤ) * (Nn:ℤ) + κ : ℤ)) : ℝ) + 1/9) / u 3 < 0 := div_neg_of_neg_of_pos h10 hc
    linarith
  refine ⟨hMnn, ?_⟩
  refine hGW.mono hlow ?_
  rw [div_le_iff₀ hc]
  push_cast
  have e1 : (e.1:ℝ) * Nn ≤ (e.1:ℝ) * (T0 * u 3 + 1) := mul_le_mul_of_nonneg_left hN2.le hj
  have e2 : (1:ℝ) ≤ ρ0 * u 3 := hρ0c
  have e3 : (e.1:ℝ) ≤ (e.1:ℝ) * (ρ0 * u 3) := le_mul_of_one_le_right hj e2
  have e4 : B / 9 ≤ (B / 9) * (ρ0 * u 3) := le_mul_of_one_le_right (by linarith) e2
  nlinarith

end Delta5.Plan.K5
