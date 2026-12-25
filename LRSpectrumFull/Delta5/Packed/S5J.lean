import Mathlib
import LRSpectrumFull.Delta5.Packed.S5I

/-!
# Packed.S5J: lane facts extracted from a passing leaf test
-/

namespace Delta5.Packed
open Delta5.N7K4 (Valid)

theorem ln_nz_of_land {A S l : ℕ} (h : Nat.land A S = S) (hS : ln S l = H) : ln A l ≠ 0 := by
  intro h0
  have := congrArg (fun x => ln x l) h
  simp only [ln_land, hS, h0] at this
  have h2 : Nat.land 0 H = 0 := by simp [land_def]
  rw [h2] at this
  have : (0 : ℕ) = H := this
  exact absurd this.symm (by decide +kernel)

theorem fixesS_lane (D Kf X sig thr t s e : ℕ) : ∀ (n acc r l : ℕ),
    ln (fixesS D Kf X sig thr t s e n acc r).1 l ≠ 0 →
      ln acc l ≠ 0 ∨ ∃ u, ln (fix1S D Kf X sig thr t s e u) l ≠ 0
  | 0, acc, r, l, h => Or.inl h
  | n + 1, acc, r, l, h => by
      have ih := fixesS_lane D Kf X sig thr t s e n _ _ l h
      rcases ih with h1 | h1
      · rw [ln_lor] at h1
        by_cases ha : ln acc l = 0
        · right
          refine ⟨Nat.land r TMASK, ?_⟩
          intro hb
          apply h1
          rw [ha, hb]; simp [lor_def]
        · exact Or.inl ha
      · exact Or.inr h1

theorem leafQS_facts (D M X t r s g Kf e r2 : ℕ) (hM : InvM M) (hD : D < 256) (hK : Kf < 256)
    (hs : s + g ≤ 7) (z : ℕ → ℝ) (hV : Valid X z) (hpos : ∀ k, k ≤ 7 → 0 < z k)
    {sg tg : ℕ → ℕ} (hsg : ∀ l, l < 64 → sg l < 2 ^ 100) (hsz : ∀ l, l % 8 ≠ 0 → sg l = 0)
    (htB : ∀ l, l < 64 → tg l < BB) (htz : ∀ l, l % 8 ≠ 0 → tg l = 0)
    (h : leafQS D M X t r s g Kf e (pk sg 64) (pk tg 64) = some r2) :
    (∀ l, l < 64 → tg l < 2 ^ 62) ∧
    (∀ a, s < a → a ≤ s + g → sg (8 * a) < tg (8 * a)) ∧
    (∀ i j, i ≤ s → j ≤ s → coefJ D Kf t j * ln M (8 * i + j) + sg (8 * i) < tg (8 * i) ∨
      ∃ a b : ℕ, 0 < a ∧ z i * (b : ℝ) ≤ (a : ℝ) * z j ∧
        coefJ D Kf t j * a * 2 ^ 40 + (sg (8 * i) + e) * b < tg (8 * i) * b + e) := by
  unfold leafQS at h
  rcases hfx : fixesS D Kf X (pk sg 64) (pk tg 64) t s e (fld t 12 8) 0 r with ⟨FIX, r3⟩
  rw [hfx] at h
  simp only at h
  by_cases hc : (Nat.beq (Nat.land (pk tg 64) HIMASK) 0 &&
          Nat.beq (Nat.land (flt (pk sg 64) (pk tg 64)) (capM s g)) (capM s g) &&
          Nat.beq (Nat.land (Nat.lor (pairsF D Kf M (pk sg 64) (pk tg 64) t s) FIX) (slowP s)) (slowP s)) = true
  · simp only [Bool.and_eq_true] at hc
    obtain ⟨⟨h1, h2⟩, h3⟩ := hc
    have h1' := Nat.eq_of_beq_eq_true h1
    have h2' := Nat.eq_of_beq_eq_true h2
    have h3' := Nat.eq_of_beq_eq_true h3
    have htg : ∀ l, l < 64 → tg l < 2 ^ 62 := by
      intro l hl
      have := congrArg (fun x => ln x l) h1'
      have hHM : ln HIMASK l = BB - 2 ^ 62 := by
        rw [HIMASK_pk, ln_pk_of_lt (f := fun _ => BB - 2 ^ 62) (fun _ _ => (by decide +kernel : BB - 2 ^ 62 < BB)) hl]
      beta_reduce at this
      rw [ln_land, hHM, ln_pk_of_lt (fun l hl => htB l hl) hl] at this
      have h0 : ln 0 l = 0 := by simp [ln]
      rw [h0] at this
      exact himask_lane (htB l hl) this
    refine ⟨htg, ?_, ?_⟩
    · intro a ha1 ha2
      have ha8 : a < 8 := by omega
      have hfl := flt_pk (f := sg) (g := tg) (fun l hl => lt_of_lt_of_le (hsg l hl) (by decide +kernel))
        (fun l hl => lt_of_lt_of_le (htg l hl) (by decide +kernel))
      rw [hfl, capM_pk s g hs] at h2'
      have hl : 8 * a < 64 := by omega
      have hS : ln (pk (fun l => if l % 8 = 0 ∧ s < l / 8 ∧ l / 8 ≤ s + g then H else 0) 64) (8 * a) = H := by
        rw [ln_pk_of_lt (fun l _ => by split_ifs <;> [exact H_lt; exact BB_pos]) hl,
          if_pos ⟨by omega, by omega, by omega⟩]
      have hnz := ln_nz_of_land h2' hS
      rw [ln_pk_of_lt (fun l _ => by split_ifs <;> [exact H_lt; exact BB_pos]) hl] at hnz
      by_contra hn
      rw [if_neg hn] at hnz
      exact hnz rfl
    · intro i j hi hj
      have hl : 8 * i + j < 64 := by omega
      rw [slowP_pk s (by omega)] at h3'
      have hS : ln (pk (fun l => if l % 8 ≤ s ∧ l / 8 ≤ s then H else 0) 64) (8 * i + j) = H := by
        rw [ln_pk_of_lt (fun l _ => by split_ifs <;> [exact H_lt; exact BB_pos]) hl,
          if_pos ⟨by omega, by omega⟩]
      have hnz := ln_nz_of_land h3' hS
      rw [ln_lor] at hnz
      by_cases hP : ln (pairsF D Kf M (pk sg 64) (pk tg 64) t s) (8 * i + j) = 0
      · right
        have hF : ln FIX (8 * i + j) ≠ 0 := by
          intro hF; apply hnz; rw [hP, hF]; simp [lor_def]
        have hF2 : ln (fixesS D Kf X (pk sg 64) (pk tg 64) t s e (fld t 12 8) 0 r).1 (8 * i + j) ≠ 0 := by
          rw [hfx]; exact hF
        rcases fixesS_lane D Kf X (pk sg 64) (pk tg 64) t s e _ _ _ _ hF2 with h0 | ⟨u, hu⟩
        · exact absurd (by simp [ln]) h0
        · obtain ⟨i', j', hi', hj', hl', hi2, hj2, a, b, ha, hz, hineq⟩ := fix1S_spec D Kf X (pk sg 64) (pk tg 64) t s e u z hV hpos _ hu
          have hi8 := fld_lt3 u 0
          have hj8 := fld_lt3 u 4
          have e1 : i' = i := by omega
          have e2 : j' = j := by omega
          subst e1; subst e2
          refine ⟨a, b, ha, hz, ?_⟩
          rwa [ln_pk_of_lt (fun l hl => lt_of_lt_of_le (hsg l hl) (by decide +kernel)) (by omega : 8 * i' < 64),
            ln_pk_of_lt htB (by omega : 8 * i' < 64)] at hineq
      · left
        rw [pairsF_pk D Kf M t hM hD hK hsg hsz htg htz s (by omega),
          ln_pk_of_lt (fun l _ => by split_ifs <;> [exact H_lt; exact BB_pos]) hl] at hP
        have hP' : (8 * i + j) % 8 ≤ s ∧ coefJ D Kf t ((8 * i + j) % 8) * ln M (8 * i + j) + sg (8 * ((8 * i + j) / 8)) < tg (8 * ((8 * i + j) / 8)) := by
          by_contra hn; exact hP (if_neg hn)
        have e1 : (8 * i + j) % 8 = j := by omega
        have e2 : (8 * i + j) / 8 = i := by omega
        rw [e1, e2] at hP'
        exact hP'.2
  · have hc' := Bool.eq_false_iff.2 hc
    rw [hc'] at h
    simp at h

end Delta5.Packed
