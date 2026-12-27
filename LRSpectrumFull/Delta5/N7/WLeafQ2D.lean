import Mathlib
import LRSpectrumFull.Delta5.N7.WLeafQ2C

/-!
# N7.WLeafQ2D: abstract lane arithmetic (LEAN_WLEAFQ2, 2026-12-26)
-/

namespace Delta5.N7acc.Q
open Delta5.N7acc

lemma base_gt_one (w : ℕ) (hw : 1 ≤ w) : 1 < 2 ^ w := by
  have : 2 ^ 1 ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw
  omega

/-- a Kronecker sum with digits `< b` is `< b^n` -/
lemma kron_lt {b : ℕ} (hb : 1 < b) (n : ℕ) (a : ℕ → ℕ) (ha : ∀ l < n, a l < b) :
    ∑ i ∈ Finset.range n, a i * b ^ i < b ^ n := by
  have : ∀ m ≤ n, ∑ i ∈ Finset.range m, a i * b ^ i < b ^ m := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      rw [Finset.sum_range_succ, pow_succ]
      have h1 := ih (by omega)
      have h2 : a m < b := ha m (by omega)
      have h3 : a m * b ^ m + b ^ m ≤ b * b ^ m := by
        have : (a m + 1) * b ^ m ≤ b * b ^ m := Nat.mul_le_mul_right _ h2
        nlinarith
      nlinarith
  exact this n le_rfl

/-- Kronecker sum modulo `b - 1` is the digit sum modulo `b - 1` -/
lemma kron_mod {b : ℕ} (hb : 1 < b) (n : ℕ) (a : ℕ → ℕ) :
    (∑ i ∈ Finset.range n, a i * b ^ i) % (b - 1) = (∑ i ∈ Finset.range n, a i) % (b - 1) := by
  have h : (∑ i ∈ Finset.range n, a i) ≡ (∑ i ∈ Finset.range n, a i * b ^ i) [MOD (b - 1)] := by
    rw [Nat.modEq_iff_dvd]
    push_cast
    rw [← Finset.sum_sub_distrib]
    apply Finset.dvd_sum
    intro i _
    have h1 : ((b : ℤ) - 1) ∣ (b : ℤ) ^ i - 1 ^ i := sub_dvd_pow_sub_pow _ _ _
    have h2 : (((b - 1 : ℕ) : ℤ)) = (b : ℤ) - 1 := by push_cast [Nat.cast_sub (by omega : 1 ≤ b)]; ring
    rw [h2]
    have : (a i : ℤ) * (b : ℤ) ^ i - (a i : ℤ) = (a i : ℤ) * ((b : ℤ) ^ i - 1 ^ i) := by ring
    rw [this]
    exact Dvd.dvd.mul_left h1 _
  exact h.symm

/-- the lane test: `V = Σ u_l B^l` with `0 ≤ u_l < B` and all lanes `≥ 2^(W-1)` in the mask -/
lemma lane_ge (W L : ℕ) (hW : 1 ≤ W) (V : ℕ) (u : ℕ → ℤ)
    (hV : (V : ℤ) = ∑ l ∈ Finset.range L, u l * ((2 ^ W : ℕ) : ℤ) ^ l)
    (hu0 : ∀ l < L, 0 ≤ u l) (hu1 : ∀ l < L, u l < ((2 ^ W : ℕ) : ℤ)) (hVlt : V < (2 ^ W) ^ L)
    (hm : V &&& (onesN W L * 2 ^ (W - 1)) = onesN W L * 2 ^ (W - 1)) :
    ∀ l < L, ((2 ^ (W - 1) : ℕ) : ℤ) ≤ u l := by
  have hb := base_gt_one W hW
  intro l hl
  have hsum := sum_dg hb L V hVlt
  have hc : ∀ l < L, ((u l).toNat : ℤ) = u l := fun l hl => Int.toNat_of_nonneg (hu0 l hl)
  have hcl : ∀ l < L, (u l).toNat < 2 ^ W := by
    intro l hl
    have := hu1 l hl
    have h2 := hc l hl
    have : ((u l).toNat : ℤ) < ((2 ^ W : ℕ) : ℤ) := by rw [h2]; exact this
    exact_mod_cast this
  have heq : ∑ i ∈ Finset.range L, dg (2 ^ W) V i * (2 ^ W) ^ i = ∑ i ∈ Finset.range L, (u i).toNat * (2 ^ W) ^ i := by
    rw [← hsum]
    have : ((V : ℕ) : ℤ) = ((∑ i ∈ Finset.range L, (u i).toNat * (2 ^ W) ^ i : ℕ) : ℤ) := by
      rw [hV]
      push_cast
      apply Finset.sum_congr rfl
      intro i hi
      rw [hc i (Finset.mem_range.1 hi)]
    exact_mod_cast this
  have hd := uniq hb L (fun i => dg (2 ^ W) V i) (fun i => (u i).toNat)
    (fun i _ => dg_lt (by positivity) _ _) hcl heq l hl
  have hge := mask_ge W L hW V hm l hl
  have hd' : dg (2 ^ W) V l = (u l).toNat := hd
  rw [hd'] at hge
  have := hc l hl
  have h2 : (((2 ^ (W - 1) : ℕ)) : ℤ) ≤ (((u l).toNat : ℕ) : ℤ) := by exact_mod_cast hge
  rw [this] at h2
  exact h2

end Delta5.N7acc.Q
