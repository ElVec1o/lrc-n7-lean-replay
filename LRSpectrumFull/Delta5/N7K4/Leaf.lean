import LRSpectrumFull.Delta5.N7K4.Meas
import LRSpectrumFull.Delta5.N7K4.Pack

/-!
# N7K4.Leaf: soundness of the leaf test (Theorem F in zone form)

`leaf_sound`: if `leafOK D M f g ms = true` and `z` satisfies all 64 bounds of `M` (and `z 0 = 1`, all `z k > 0`) then there is a
time `t` in round `m_0 ∈ {0,1}` with `t z_i ∈ K(1/D)` for `i = 0..7`.
Real-analysis input: `nested` (Lemma A and the nesting) and `lemB` (the measure bound).
-/

open CoveringAtInfinity

namespace Delta5.N7K4

/-! ## relations -/

theorem Rel.scale {st : Bool} {c x y : ℝ} (hc : 0 < c) (h : Rel st (c * x) (c * y)) : Rel st x y := by
  cases st <;> simp [Rel] at h ⊢
  · exact le_of_mul_le_mul_left h hc
  · exact lt_of_mul_lt_mul_left h hc.le

theorem Rel.mono_left {st : Bool} {x x' y : ℝ} (h : Rel st x y) (hx : x' ≤ x) : Rel st x' y := by
  cases st <;> simp [Rel] at h ⊢ <;> linarith

theorem relB_sound {st : Bool} {x y : ℕ} (h : relB st x y = true) : Rel st (x : ℝ) (y : ℝ) := by
  cases st
  · simp only [relB, cond_false, Nat.ble_eq] at h
    simp only [Rel]; simp only [Bool.false_eq_true, if_false]; exact_mod_cast h
  · simp only [relB, cond_true, Nat.blt_eq] at h
    simp only [Rel]; simp only [if_true]; exact_mod_cast h

theorem allLt_sound {P : ℕ → Bool} : ∀ {n}, allLt P n = true → ∀ k, k < n → P k = true := by
  intro n
  induction n with
  | zero => intro _ k hk; omega
  | succ n ih =>
    intro h k hk
    simp only [allLt, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with h' | h'
    · exact ih h.2 k h'
    · subst h'; exact h.1

/-! ## weighted sums -/

noncomputable def wsR (z : ℕ → ℝ) : ℕ → List ℕ → ℝ
  | _, [] => 0
  | k0, w :: W => (w : ℝ) / z k0 + wsR z (k0 + 1) W

theorem wsR_map2 (z : ℕ → ℝ) : ∀ (W : List ℕ) (k0 : ℕ), wsR z k0 (W.map (fun w => 2 * w)) = 2 * wsR z k0 W := by
  intro W
  induction W with
  | nil => intro k0; simp [wsR]
  | cons w W ih =>
    intro k0
    simp only [List.map_cons, wsR]
    rw [ih]; push_cast; ring

theorem wsR_replicate (z : ℕ → ℝ) (c : ℕ) : ∀ (r k0 : ℕ), wsR z k0 (List.replicate r c) = (c : ℝ) * sumInv z k0 r := by
  intro r
  induction r with
  | zero => intro k0; simp [wsR, sumInv]
  | succ r ih =>
    intro k0
    simp only [List.replicate_succ, wsR]
    rw [ih]
    unfold sumInv
    rw [Finset.sum_range_succ']
    have : ∑ t ∈ Finset.range r, 1 / z (k0 + (t + 1)) = ∑ t ∈ Finset.range r, 1 / z (k0 + 1 + t) :=
      Finset.sum_congr rfl (fun t _ => by rw [show k0 + (t + 1) = k0 + 1 + t by ring])
    rw [this, add_zero]
    ring

theorem Wl_length (Kf c : ℕ) : ∀ g r, (Wl Kf c g r).length = g + r := by
  intro g
  induction g with
  | zero => intro r; simp [Wl]
  | succ g ih => intro r; simp [Wl, ih]; ring

theorem NN_eq (z : ℕ → ℝ) (D Kf c : ℕ) (hD : 0 < D) (hK : 0 < Kf) (r : ℕ) :
    ∀ g k0, NN (1 / (D : ℝ)) (2 * c / ((D : ℝ) * Kf)) z r g k0 = wsR z k0 (Wl Kf c g r) / ((D : ℝ) * Kf) := by
  intro g
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have hK' : (0 : ℝ) < Kf := by exact_mod_cast hK
  induction g with
  | zero =>
    intro k0
    simp only [NN, Wl]
    rw [wsR_replicate]
    push_cast
    field_simp
  | succ g ih =>
    intro k0
    simp only [NN, Wl, wsR]
    rw [ih, wsR_map2]
    push_cast
    field_simp

/-! ## soundness of `wsig` -/

theorem wsig_sound {M : Mat} {z : ℕ → ℝ} (hV : Valid M z) (hpos : ∀ k, k ≤ 7 → 0 < z k) (i : ℕ) (hi : i < 8) :
    ∀ (W : List ℕ) (k0 : ℕ), k0 + W.length ≤ 8 → ∀ n d, wsig M i k0 W = (n, d) → 0 < d →
      z i * wsR z k0 W ≤ (n : ℝ) / d := by
  intro W
  induction W with
  | nil =>
    intro k0 _ n d h hd
    simp only [wsig, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [wsR]
  | cons w W ih =>
    intro k0 hk n d h hd
    simp only [List.length_cons] at hk
    have hk0 : k0 < 8 := by omega
    unfold wsig at h
    cases hr : wsig M i (k0 + 1) W with
    | mk n' d' =>
      rw [hr] at h
      simp only at h
      cases hb : Nat.beq (eP (ent M i k0)) 0
      · rw [hb] at h
        simp only [cond_false, Prod.mk.injEq] at h
        obtain ⟨hn, hdd⟩ := h
        subst hn; subst hdd
        have hpne : eP (ent M i k0) ≠ 0 := by
          intro e; rw [e] at hb; simp at hb
        have hd' : 0 < d' * eQ (ent M i k0) := hd
        have hd1 : 0 < d' := Nat.pos_of_mul_pos_left hd' |> fun h => by
          rcases Nat.eq_zero_or_pos d' with h0 | h0
          · rw [h0] at hd'; simp at hd'
          · exact h0
        have hq1 : 0 < eQ (ent M i k0) := by
          rcases Nat.eq_zero_or_pos (eQ (ent M i k0)) with h0 | h0
          · rw [h0] at hd'; simp at hd'
          · exact h0
        have ihh := ih (k0 + 1) (by omega) n' d' hr hd1
        have hzk : 0 < z k0 := hpos k0 (by omega)
        have hok := ent_ok hV hi hk0
        rcases hok with hok | hok
        · exact absurd hok hpne
        set p := eP (ent M i k0) with hp
        set q := eQ (ent M i k0) with hq
        have hq' : (0 : ℝ) < q := by exact_mod_cast hq1
        have hd'' : (0 : ℝ) < d' := by exact_mod_cast hd1
        have hzi : 0 < z i := hpos i (by omega)
        have h1 : z i / z k0 ≤ (p : ℝ) / q := by
          rw [div_le_div_iff₀ hzk hq']; linarith
        have h2 : z i * ((w : ℝ) / z k0) ≤ (w : ℝ) * ((p : ℝ) / q) := by
          rw [← mul_div_assoc, mul_comm (z i), mul_div_assoc]
          exact mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
        calc z i * ((w : ℝ) / z k0 + wsR z (k0 + 1) W)
            = z i * ((w : ℝ) / z k0) + z i * wsR z (k0 + 1) W := by ring
          _ ≤ (w : ℝ) * ((p : ℝ) / q) + (n' : ℝ) / d' := add_le_add h2 ihh
          _ = ((n' * q + w * p * d' : ℕ) : ℝ) / ((d' * q : ℕ) : ℝ) := by
              push_cast; field_simp; ring
      · rw [hb] at h
        simp only [cond_true, Prod.mk.injEq] at h
        obtain ⟨_, hdd⟩ := h
        subst hdd; omega

end Delta5.N7K4
