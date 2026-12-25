import LRSpectrumFull.Delta5.N7K4.Leaf

/-!
# N7K4.Leaf2: rows, caps, the base cases, `leaf_sound`
-/

open CoveringAtInfinity

namespace Delta5.N7K4

theorem beq_true_of_eq {i j : ℕ} (h : i = j) : Nat.beq i j = true := by subst h; exact Nat.beq_refl i
theorem beq_false_of_ne {i j : ℕ} (h : i ≠ j) : Nat.beq i j = false := by
  cases hb : Nat.beq i j
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true hb) h

theorem eP_oneE : eP oneE = 1 := by unfold eP oneE T; norm_num
theorem eQ_oneE : eQ oneE = 1 := by unfold eQ oneE T; norm_num

theorem pair_sound (D Kf : ℕ) (hD : 1 ≤ D) (hK : 0 < Kf) (st : Bool) {M : Mat} {z : ℕ → ℝ} (hV : Valid M z)
    (hpos : ∀ k, k ≤ 7 → 0 < z k) (ms : List ℕ) {i j : ℕ} (hi : i < 8) (hj : j < 8) {n d : ℕ} (hd : 0 < d)
    (Ws : ℝ) (hW : z i * Ws ≤ (n : ℝ) / d)
    (h : pairOK D Kf st M ms i j n d = true) :
    Rel st (((lgetN ms j : ℝ) + 1 / (D : ℝ)) / z j + Ws / ((D : ℝ) * Kf))
           (((lgetN ms i : ℝ) + 1 - 1 / (D : ℝ)) / z i) := by
  unfold pairOK at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨hp, hrel⟩ := h
  have hzi : 0 < z i := hpos i (by omega)
  have hzj : 0 < z j := hpos j (by omega)
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have hK' : (0 : ℝ) < Kf := by exact_mod_cast hK
  have hD1 : ((D - 1 : ℕ) : ℝ) = (D : ℝ) - 1 := by rw [Nat.cast_sub hD]; simp
  -- the entry
  have key : ∃ p q : ℕ, 0 < p ∧ z i * (q : ℝ) ≤ (p : ℝ) * z j ∧
      relB st (((D * lgetN ms j + 1) * Kf) * p * d + n * q) (((D * lgetN ms i + (D - 1)) * Kf) * q * d) = true := by
    by_cases hij : i = j
    · subst hij
      rw [beq_true_of_eq rfl] at hp hrel
      simp only [cond_true, eP_oneE, eQ_oneE] at hp hrel
      exact ⟨1, 1, by norm_num, by simp, hrel⟩
    · rw [beq_false_of_ne hij] at hp hrel
      simp only [cond_false] at hp hrel
      have hp' : 0 < eP (ent M i j) := by simpa using hp
      refine ⟨eP (ent M i j), eQ (ent M i j), hp', ?_, hrel⟩
      rcases ent_ok hV hi hj with h0 | h0
      · omega
      · exact h0
  obtain ⟨p, q, hp0, hpq, hrel⟩ := key
  have hq : 0 < q := by
    rcases Nat.eq_zero_or_pos q with h0 | h0
    · exfalso
      subst h0
      have hrR := relB_sound hrel
      have hpos' : (0 : ℝ) < ((D * lgetN ms j + 1) * Kf) * p * d := by
        have : 0 < ((D * lgetN ms j + 1) * Kf) * p * d := by positivity
        exact_mod_cast this
      cases st <;> simp [Rel] at hrR <;> push_cast at hrR <;> nlinarith
    · exact h0
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hrR := relB_sound hrel
  push_cast at hrR
  rw [hD1] at hrR
  set a : ℝ := ((D : ℝ) * (lgetN ms j : ℝ) + 1) * Kf with ha
  set R : ℝ := ((D : ℝ) * (lgetN ms i : ℝ) + ((D : ℝ) - 1)) * Kf with hR
  have step1 : Rel st (a * ((p : ℝ) / q) + (n : ℝ) / d) R := by
    apply Rel.scale (c := (q : ℝ) * d) (by positivity)
    have e1 : (q : ℝ) * d * (a * ((p : ℝ) / q) + (n : ℝ) / d) = a * p * d + n * q := by field_simp
    have e2 : (q : ℝ) * d * R = R * q * d := by ring
    rw [e1, e2]; exact hrR
  have hzz : z i / z j ≤ (p : ℝ) / q := by
    rw [div_le_div_iff₀ hzj hq']; linarith
  have ha0 : 0 ≤ a := by positivity
  have step2 : Rel st (a * (z i / z j) + z i * Ws) R := by
    apply Rel.mono_left step1
    have := mul_le_mul_of_nonneg_left hzz ha0
    linarith
  apply Rel.scale (c := (D : ℝ) * Kf * z i) (by positivity)
  have e3 : (D : ℝ) * Kf * z i * (((lgetN ms j : ℝ) + 1 / (D : ℝ)) / z j + Ws / ((D : ℝ) * Kf)) =
      a * (z i / z j) + z i * Ws := by
    rw [ha]; field_simp
  have e4 : (D : ℝ) * Kf * z i * (((lgetN ms i : ℝ) + 1 - 1 / (D : ℝ)) / z i) = R := by
    rw [hR]; field_simp; ring
  rw [e3, e4]; exact step2

theorem row_sound (D Kf : ℕ) (hD : 1 ≤ D) (hK : 0 < Kf) (st : Bool) {M : Mat} {z : ℕ → ℝ} (hV : Valid M z)
    (hpos : ∀ k, k ≤ 7 → 0 < z k) (ms W : List ℕ) (s i : ℕ) (hs : s + 1 + W.length ≤ 8) (his : i ≤ s)
    (h : rowOK D Kf st M ms W s i = true) :
    ∀ j, j ≤ s → Rel st (((lgetN ms j : ℝ) + 1 / (D : ℝ)) / z j + wsR z (s + 1) W / ((D : ℝ) * Kf))
           (((lgetN ms i : ℝ) + 1 - 1 / (D : ℝ)) / z i) := by
  unfold rowOK at h
  cases hw : wsig M i (s + 1) W with
  | mk n d =>
    rw [hw] at h
    simp only [Bool.and_eq_true, Nat.blt_eq] at h
    obtain ⟨hd, hall⟩ := h
    have hW := wsig_sound hV hpos i (by omega) W (s + 1) hs n d hw hd
    intro j hj
    exact pair_sound D Kf hD hK st hV hpos ms (by omega) (by omega) hd _ hW (allLt_sound hall j (by omega))

/-! ## caps -/

theorem caps_sound (D Kf c : ℕ) (hD : 3 ≤ D) (hK : 0 < Kf) (st : Bool) {M : Mat} {z : ℕ → ℝ} (hV : Valid M z)
    (hpos : ∀ k, k ≤ 7 → 0 < z k) (r : ℕ) :
    ∀ (g k0 : ℕ), k0 + g + r ≤ 8 → capsOK D Kf c st M r g k0 = true →
      Caps (1 / (D : ℝ)) (2 * c / ((D : ℝ) * Kf)) z st r g k0 := by
  intro g
  have hD' : (0 : ℝ) < D := by exact_mod_cast (by omega : 0 < D)
  have hK' : (0 : ℝ) < Kf := by exact_mod_cast hK
  have hD2 : ((D - 2 : ℕ) : ℝ) = (D : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; simp
  induction g with
  | zero => intro k0 _ _; trivial
  | succ g ih =>
    intro k0 hk h
    simp only [capsOK, Bool.and_eq_true] at h
    obtain ⟨hh, hrest⟩ := h
    refine ⟨?_, ih (k0 + 1) (by omega) hrest⟩
    cases hw : wsig M k0 (k0 + 1) (Wl Kf c g r) with
    | mk n d =>
      rw [hw] at hh
      simp only [Bool.and_eq_true, Nat.blt_eq] at hh
      obtain ⟨hd, hrel⟩ := hh
      have hlen := Wl_length Kf c g r
      have hW := wsig_sound hV hpos k0 (by omega) (Wl Kf c g r) (k0 + 1) (by omega) n d hw hd
      have hrR := relB_sound hrel
      push_cast at hrR
      rw [hD2] at hrR
      have hd' : (0 : ℝ) < d := by exact_mod_cast hd
      have hzk : 0 < z k0 := hpos k0 (by omega)
      have s1 : Rel st ((n : ℝ) / d) (((D : ℝ) - 2) * Kf) := by
        apply Rel.scale (c := (d : ℝ)) hd'
        have e1 : (d : ℝ) * ((n : ℝ) / d) = n := by field_simp
        rw [e1]
        have e2 : (d : ℝ) * ((((D : ℝ) - 2) * Kf)) = ((D : ℝ) - 2) * Kf * d := by ring
        rw [e2]; exact hrR
      have s2 : Rel st (z k0 * wsR z (k0 + 1) (Wl Kf c g r)) (((D : ℝ) - 2) * Kf) := s1.mono_left hW
      rw [NN_eq z D Kf c (by omega) hK]
      apply Rel.scale (c := (D : ℝ) * Kf * z k0) (by positivity)
      have e3 : (D : ℝ) * Kf * z k0 * (wsR z (k0 + 1) (Wl Kf c g r) / ((D : ℝ) * Kf)) =
          z k0 * wsR z (k0 + 1) (Wl Kf c g r) := by field_simp
      have e4 : (D : ℝ) * Kf * z k0 * ((1 - 2 * (1 / (D : ℝ))) / z k0) = ((D : ℝ) - 2) * Kf := by
        field_simp
      rw [e3, e4]; exact s2

/-! ## the base cases of the nested induction -/

theorem base_ok (z : ℕ → ℝ) (D r Kf c : ℕ) (hD : 3 ≤ D)
    (h1 : r ≤ 1 → Kf = 1 ∧ c = 1) (h2 : 2 ≤ r → Kf = D - 2 * r ∧ c = D - 2 ∧ 2 * r < D) :
    ∀ k0 A B, (∀ k, k0 ≤ k → k < k0 + r → 0 < z k) → A ≤ B →
      Rel (Nat.ble 2 r) (NN (1 / (D : ℝ)) (2 * c / ((D : ℝ) * Kf)) z r 0 k0) (B - A) →
      ∃ t, A ≤ t ∧ t ≤ B ∧ ∀ k, k0 ≤ k → k < k0 + r → Gd (1 / (D : ℝ)) (t * z k) := by
  intro k0 A B hz hAB hrel
  have hD' : (3 : ℝ) ≤ D := by exact_mod_cast hD
  have hδ0 : 0 < 1 / (D : ℝ) := by positivity
  have hδ1 : 2 * (1 / (D : ℝ)) < 1 := by
    rw [mul_one_div, div_lt_one (by linarith)]; linarith
  rcases Nat.lt_or_ge r 2 with hr | hr
  · have hb : Nat.ble 2 r = false := by
      cases h : Nat.ble 2 r
      · rfl
      · have := Nat.le_of_ble_eq_true h; omega
    rw [hb] at hrel
    rcases Nat.eq_zero_or_pos r with h0 | h0
    · subst h0
      exact ⟨A, le_refl _, hAB, fun k a b => by omega⟩
    · have hr1 : r = 1 := by omega
      subst hr1
      obtain ⟨hK1, hc1⟩ := h1 (le_refl _)
      subst hK1; subst hc1
      simp only [NN, sumInv, Finset.sum_range_one, add_zero, Rel] at hrel
      simp only [Bool.false_eq_true, if_false] at hrel
      have hzk : 0 < z k0 := hz k0 le_rfl (by omega)
      have hlen : 2 * (1 / (D : ℝ)) / z k0 ≤ B - A := by
        have e : 2 * (1 / (D : ℝ)) / z k0 = 2 * ((1 : ℕ) : ℝ) / ((D : ℝ) * ((1 : ℕ) : ℝ)) * (1 / z k0) := by
          push_cast; field_simp
        rw [e]; exact hrel
      obtain ⟨a', b', ha1, ha2, hb1, hlen', hgood⟩ := lemA_t hδ0 hδ1 hzk hlen
      refine ⟨a', by linarith, by linarith, fun k hk1 hk2 => ?_⟩
      have : k = k0 := by omega
      subst this
      exact hgood a' le_rfl ha2
  · have hb : Nat.ble 2 r = true := Nat.ble_eq_true_of_le hr
    rw [hb] at hrel
    obtain ⟨hK, hc, h2r⟩ := h2 hr
    simp only [Rel, if_true] at hrel
    -- cR (1 - 2 r δ) = 2 δ (1 - 2 δ)
    have hKr : (Kf : ℝ) = (D : ℝ) - 2 * r := by rw [hK, Nat.cast_sub (by omega)]; push_cast; ring
    have hcr : (c : ℝ) = (D : ℝ) - 2 := by rw [hc, Nat.cast_sub (by omega)]; push_cast; ring
    have h2r' : 2 * (r : ℝ) < D := by exact_mod_cast h2r
    have hKpos : 0 < (D : ℝ) - 2 * r := by linarith
    have hpos1 : 0 < 1 - 2 * (r : ℝ) * (1 / (D : ℝ)) := by
      have : 1 - 2 * (r : ℝ) * (1 / (D : ℝ)) = ((D : ℝ) - 2 * r) / D := by field_simp
      rw [this]; positivity
    simp only [NN] at hrel
    have hSn : 0 ≤ sumInv z k0 r := sumInv_nonneg z k0 r hz
    have key : 2 * (1 / (D : ℝ)) * (1 - 2 * (1 / (D : ℝ))) * sumInv z k0 r <
        (B - A) * (1 - 2 * (r : ℝ) * (1 / (D : ℝ))) := by
      have e : 2 * (c : ℝ) / ((D : ℝ) * Kf) * (1 - 2 * (r : ℝ) * (1 / (D : ℝ))) =
          2 * (1 / (D : ℝ)) * (1 - 2 * (1 / (D : ℝ))) := by
        rw [hKr, hcr]; field_simp
      calc 2 * (1 / (D : ℝ)) * (1 - 2 * (1 / (D : ℝ))) * sumInv z k0 r
          = (2 * (c : ℝ) / ((D : ℝ) * Kf) * sumInv z k0 r) * (1 - 2 * (r : ℝ) * (1 / (D : ℝ))) := by
            rw [← e]; ring
        _ < (B - A) * (1 - 2 * (r : ℝ) * (1 / (D : ℝ))) := mul_lt_mul_of_pos_right hrel hpos1
    exact lemB hδ0 hδ1 z k0 r hz A B hAB (by simpa [mul_comm, mul_assoc, mul_left_comm] using key)

end Delta5.N7K4
