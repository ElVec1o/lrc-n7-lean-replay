import Mathlib
import LRSpectrumFull.Delta5.Packed.S3Upd

/-!
# Packed.S4Valid: validity of the fixed-point matrix `M` and its preservation by `updF`
-/

namespace Delta5.Packed

/-- lane `8a+b` is `v`: if `v < INF` then `z_a 2^40 ≤ v z_b` -/
def ValidL (M : ℕ) (z : ℕ → ℝ) : Prop :=
  ∀ l, l < 64 → ln M l < INF → z (l / 8) * (2 : ℝ) ^ 40 ≤ (ln M l : ℝ) * z (l % 8)

theorem ceilN_ge (n : ℕ) : n ≤ ceilN n * 2 ^ 40 := by
  unfold ceilN
  have h1 := Nat.div_add_mod (n + (2 ^ 40 - 1)) (2 ^ 40)
  have h2 := Nat.mod_lt (n + (2 ^ 40 - 1)) (show 0 < 2 ^ 40 by positivity)
  rw [mul_comm]
  omega

theorem ceilN_ge_real (n : ℕ) : (n : ℝ) ≤ (ceilN n : ℝ) * 2 ^ 40 := by
  have := ceilN_ge n
  exact_mod_cast this

theorem cfix_ge (p q : ℕ) (hq : 0 < q) : p * 2 ^ 40 ≤ cfix p q * q := by
  have hK : ONEK = 2 ^ 40 := by decide +kernel
  have e : cfix p q = (p * 2 ^ 40 + q - 1) / q := by unfold cfix; rw [hK]; rfl
  rw [e]
  have h1 := Nat.div_add_mod (p * 2 ^ 40 + q - 1) q
  have h2 := Nat.mod_lt (p * 2 ^ 40 + q - 1) hq
  rw [Nat.mul_comm ((p * 2 ^ 40 + q - 1) / q) q]
  generalize q * ((p * 2 ^ 40 + q - 1) / q) = w at h1 ⊢
  generalize (p * 2 ^ 40 + q - 1) % q = r at h1 h2
  omega

theorem edge_of (z : ℕ → ℝ) (i j p q : ℕ) (hq : 0 < q) (hzj : 0 < z j) (h : z i * (q : ℝ) ≤ (p : ℝ) * z j) :
    z i * (2 : ℝ) ^ 40 ≤ (cfix p q : ℝ) * z j := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have h1 : ((p * 2 ^ 40 : ℕ) : ℝ) ≤ ((cfix p q * q : ℕ) : ℝ) := by exact_mod_cast cfix_ge p q hq
  push_cast at h1
  have : z i * (2 : ℝ) ^ 40 * q ≤ (cfix p q : ℝ) * z j * q := by nlinarith [mul_pos hzj hq']
  exact le_of_mul_le_mul_right this hq'

theorem InvM_of_lanes {f : ℕ → ℕ} (h : ∀ l, l < 64 → f l ≤ INF) : InvM (pk f 64) := by
  refine ⟨pk_lt 64 (fun l hl => lt_of_le_of_lt (h l hl) INF_lt_BB), fun l => ?_⟩
  rw [ln_pk 64 (fun l hl => lt_of_le_of_lt (h l hl) INF_lt_BB)]
  split_ifs with hl
  · exact h l hl
  · exact Nat.zero_le _

theorem updF_inv {M : ℕ} (hM : InvM M) (i j c : ℕ) (hc : c < CMAX) : InvM (updF M i j c) := by
  rw [updF_pk hM i j c hc]
  apply InvM_of_lanes
  intro l _
  split_ifs with h
  · exact le_trans h.2.2.le (hM.2 l)
  · exact hM.2 l

theorem updF_valid {M : ℕ} (hM : InvM M) {z : ℕ → ℝ} (hV : ValidL M z) (hpos : ∀ k, k ≤ 7 → 0 < z k)
    {i j c : ℕ} (hi : i < 8) (hj : j < 8) (hc : c < CMAX) (hedge : z i * (2 : ℝ) ^ 40 ≤ (c : ℝ) * z j) :
    ValidL (updF M i j c) z := by
  have hlane : ∀ l, l < 64 → ln (updF M i j c) l = if selL M i j c l then candL M i j c l else ln M l := by
    intro l hl
    rw [updF_pk hM i j c hc, ln_pk 64 (fun l hl => by
      split_ifs with h
      · exact lt_of_le_of_lt (le_trans h.2.2.le (hM.2 l)) INF_lt_BB
      · exact lt_of_le_of_lt (hM.2 l) INF_lt_BB), if_pos hl]
  intro l hl hlt
  rw [hlane l hl] at hlt ⊢
  by_cases hs : selL M i j c l
  · rw [if_pos hs] at hlt ⊢
    have hs1 := hs.1.1
    have hs2 := hs.1.2
    have hs3 : rfL M j (l % 8) < iR (l % 8) := hs.2.1
    have hl8 : l / 8 < 8 := by omega
    have hl8' : l % 8 < 8 := by omega
    have e1 : cfL M i (8 * (l / 8)) = ln M (8 * (l / 8) + i) := by simp [cfL, add_comm]
    have e2 : rfL M j (l % 8) = ln M (l % 8 + 8 * j) := by simp [rfL, hl8']
    have hiC : iC (8 * (l / 8)) = INF := by simp [iC]
    have hiR : iR (l % 8) = INF := by simp [iR, hl8']
    rw [e1, hiC] at hs1
    have hx : xmL M i c (8 * (l / 8)) = ceilN (ln M (8 * (l / 8) + i) * c) := by
      unfold xmL; rw [e1, hiC, if_pos hs1]
    rw [hx, hiC] at hs2
    rw [e2, hiR] at hs3
    have hcand : candL M i j c l = ceilN (ceilN (ln M (8 * (l / 8) + i) * c) * ln M (l % 8 + 8 * j)) := by
      unfold candL
      rw [if_pos (show e2L M i c (8 * (l / 8)) from hs.1), if_pos (show e3L M j (l % 8) from hs.2.1), hx, e2]
    rw [hcand]
    have V1 := hV (8 * (l / 8) + i) (by omega) (by omega)
    have V2 := hV (l % 8 + 8 * j) (by omega) (by omega)
    rw [show (8 * (l / 8) + i) / 8 = l / 8 by omega, show (8 * (l / 8) + i) % 8 = i by omega] at V1
    rw [show (l % 8 + 8 * j) / 8 = j by omega, show (l % 8 + 8 * j) % 8 = l % 8 by omega] at V2
    set ca : ℝ := (ln M (8 * (l / 8) + i) : ℝ) with hca
    set rb : ℝ := (ln M (l % 8 + 8 * j) : ℝ) with hrb
    set x : ℝ := (ceilN (ln M (8 * (l / 8) + i) * c) : ℝ) with hxr
    set cd : ℝ := (ceilN (ceilN (ln M (8 * (l / 8) + i) * c) * ln M (l % 8 + 8 * j)) : ℝ) with hcd
    have hK : (0 : ℝ) < 2 ^ 40 := by positivity
    have c1 : ca * (c : ℝ) ≤ x * 2 ^ 40 := by
      have := ceilN_ge_real (ln M (8 * (l / 8) + i) * c)
      push_cast at this; exact this
    have c2 : x * rb ≤ cd * 2 ^ 40 := by
      have := ceilN_ge_real (ceilN (ln M (8 * (l / 8) + i) * c) * ln M (l % 8 + 8 * j))
      push_cast at this; exact this
    have hca0 : 0 ≤ ca := Nat.cast_nonneg _
    have hx0 : 0 ≤ x := Nat.cast_nonneg _
    have zi := hpos i (by omega)
    have zj := hpos j (by omega)
    have za := hpos (l / 8) (by omega)
    have zb := hpos (l % 8) (by omega)
    have s3 : z (l / 8) * 2 ^ 40 ≤ x * z j := by
      have : z (l / 8) * 2 ^ 40 * 2 ^ 40 ≤ x * z j * 2 ^ 40 := by
        calc z (l / 8) * 2 ^ 40 * 2 ^ 40 ≤ ca * z i * 2 ^ 40 := by nlinarith
          _ ≤ ca * ((c : ℝ) * z j) := by nlinarith
          _ = (ca * c) * z j := by ring
          _ ≤ (x * 2 ^ 40) * z j := by nlinarith
          _ = x * z j * 2 ^ 40 := by ring
      exact le_of_mul_le_mul_right this hK
    have : z (l / 8) * 2 ^ 40 * 2 ^ 40 ≤ cd * z (l % 8) * 2 ^ 40 := by
      calc z (l / 8) * 2 ^ 40 * 2 ^ 40 ≤ x * z j * 2 ^ 40 := by nlinarith
        _ ≤ x * (rb * z (l % 8)) := by nlinarith
        _ = (x * rb) * z (l % 8) := by ring
        _ ≤ (cd * 2 ^ 40) * z (l % 8) := by nlinarith
        _ = cd * z (l % 8) * 2 ^ 40 := by ring
    exact le_of_mul_le_mul_right this hK
  · rw [if_neg hs] at hlt ⊢
    exact hV l hl hlt

end Delta5.Packed
