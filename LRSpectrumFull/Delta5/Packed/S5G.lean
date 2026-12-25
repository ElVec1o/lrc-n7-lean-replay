import Mathlib
import LRSpectrumFull.Delta5.Packed.S5F

/-!
# Packed.S5G: `slowP`, `capM`, the `HIMASK` check, and `lane`
-/

namespace Delta5.Packed

theorem NL_eq : NL = 64 := by decide +kernel

theorem lane_eq (V l : ℕ) : lane V l = ln V l := by
  have h := ln_shr V l 0
  rw [zero_add] at h
  rw [← h]
  unfold lane ln
  simp only [pow_zero, Nat.div_one]
  show (Nat.shiftRight V (128 * l)) &&& BM = Nat.shiftRight V (128 * l) % BB
  rw [show BM = 2 ^ 128 - 1 by decide +kernel, Nat.and_two_pow_sub_one_eq_mod]

theorem ones8_mask (lo hi : ℕ) (hhi : hi ≤ 64) :
    Nat.land ONES8 (lanesR lo hi) = pk (fun l => if lo ≤ l ∧ l < hi then (if l % 8 = 0 then 1 else 0) else 0) 64 := by
  have hb : ∀ l, l < 64 → (if l % 8 = 0 then 1 else 0) < BB := by
    intro l _; split_ifs
    · decide +kernel
    · exact BB_pos
  rw [lanesR_pk' lo hi 64 hhi, ONES8_pk, pk_land (fun l hl => hb l hl) (fun l _ => bm_lt _)]
  apply pk_congr; intro l hl
  rw [land_mask _ (hb l hl)]

theorem capM_pk (s g : ℕ) (hsg : s + g ≤ 7) :
    capM s g = pk (fun l => if l % 8 = 0 ∧ s < l / 8 ∧ l / 8 ≤ s + g then H else 0) 64 := by
  unfold capM
  rw [show Nat.land ONES8 (lanesR (Nat.mul 8 (Nat.add s 1)) (Nat.add (Nat.mul 8 (Nat.add s g)) 1))
      = pk (fun l => if 8 * (s + 1) ≤ l ∧ l < 8 * (s + g) + 1 then (if l % 8 = 0 then 1 else 0) else 0) 64
      from ones8_mask _ _ (by show 8 * (s + g) + 1 ≤ 64; omega)]
  show H * pk _ 64 = _
  rw [Nat.mul_comm, pk_mul]
  apply pk_congr; intro l hl
  by_cases h1 : l % 8 = 0 ∧ s < l / 8 ∧ l / 8 ≤ s + g
  · rw [if_pos h1, if_pos ⟨by omega, by omega⟩, if_pos h1.1]; simp
  · rw [if_neg h1]
    by_cases h2 : 8 * (s + 1) ≤ l ∧ l < 8 * (s + g) + 1
    · rw [if_pos h2, if_neg (by omega)]; simp
    · rw [if_neg h2]; simp

theorem slowP_pk (s : ℕ) (hs : s ≤ 7) :
    slowP s = pk (fun l => if l % 8 ≤ s ∧ l / 8 ≤ s then H else 0) 64 := by
  have hA := ones8_mask 0 (8 * s + 1) (by omega)
  have hB : Nat.land ONES (lanesR 0 (Nat.add s 1)) = pk (fun l => if l < s + 1 then 1 else 0) 8 := by
    rw [ONES_pk, NL_eq, lanesR_pk' 0 (s + 1) 64 (by omega)]
    have hb1 : ∀ l, l < 64 → (1 : ℕ) < BB := fun _ _ => by decide +kernel
    rw [pk_land (fun l hl => hb1 l hl) (fun l _ => bm_lt _)]
    rw [pk_extend (n := 8) (by omega)]
    · apply pk_congr; intro l hl
      rw [land_mask _ (by decide +kernel)]
      by_cases h : l < s + 1
      · rw [if_pos ⟨by omega, h⟩, if_pos h]
      · rw [if_neg (fun hh => h hh.2), if_neg h]
    · intro l h1 h2
      rw [land_mask _ (by decide +kernel), if_neg (fun hh => by omega)]
  unfold slowP
  rw [show lanesR 0 (Nat.add (Nat.mul 8 s) 1) = lanesR 0 (8 * s + 1) from rfl, hA, show lanesR 0 (Nat.add s 1) = lanesR 0 (s + 1) from rfl, hB]
  show H * pk _ 64 * pk _ 8 = _
  rw [Nat.mul_comm H, pk_mul, pk_mul_pk, pk_extend (n := 64) (by omega)]
  · apply pk_congr; intro t ht
    rw [Finset.sum_eq_single (t % 8)]
    · have hk8 : t % 8 < 8 := Nat.mod_lt _ (by norm_num)
      have hle : t % 8 ≤ t := Nat.mod_le _ _
      have hd : t - t % 8 = 8 * (t / 8) := by omega
      rw [if_pos ⟨hle, by omega⟩, hd]
      by_cases h1 : t % 8 ≤ s ∧ t / 8 ≤ s
      · have a1 : 0 ≤ 8 * (t / 8) ∧ 8 * (t / 8) < 8 * s + 1 := ⟨Nat.zero_le _, by omega⟩
        have a2 : 8 * (t / 8) % 8 = 0 := by omega
        have a3 : t % 8 < s + 1 := by omega
        rw [if_pos a1, if_pos a2, if_pos a3, if_pos h1]; simp
      · by_cases h2 : t % 8 ≤ s
        · have a1 : ¬ (0 ≤ 8 * (t / 8) ∧ 8 * (t / 8) < 8 * s + 1) := by omega
          rw [if_neg h1, if_neg a1]; simp
        · have a3 : ¬ (t % 8 < s + 1) := by omega
          rw [if_neg h1, if_neg a3]; simp
    · intro k hk hne
      have hk8 := Finset.mem_range.1 hk
      by_cases h : k ≤ t ∧ t - k < 64
      · rw [if_pos h]
        have hn : ¬ ((t - k) % 8 = 0) := by omega
        by_cases hx : 0 ≤ t - k ∧ t - k < 8 * s + 1
        · rw [if_pos hx, if_neg hn]; simp
        · rw [if_neg hx]; simp
      · rw [if_neg h]
    · intro h; exact absurd (Finset.mem_range.2 (Nat.mod_lt _ (by norm_num))) h
  · intro t h1 h2
    apply Finset.sum_eq_zero
    intro k hk
    have hk8 := Finset.mem_range.1 hk
    by_cases h : k ≤ t ∧ t - k < 64
    · rw [if_pos h]
      have hx : ¬ (0 ≤ t - k ∧ t - k < 8 * s + 1) := by omega
      rw [if_neg hx]; simp
    · rw [if_neg h]

theorem himask_tb : ∀ k, k < 128 → 62 ≤ k → Nat.testBit (BB - 2 ^ 62) k = true := by decide +kernel

theorem himask_lane {x : ℕ} (hx : x < BB) (h : Nat.land x (BB - 2 ^ 62) = 0) : x < 2 ^ 62 := by
  by_contra hc
  push_neg at hc
  have hx0 : x ≠ 0 := by have : 0 < 2 ^ 62 := by positivity
                         omega
  have hk := Nat.testBit_log2 hx0
  have hk1 : 62 ≤ x.log2 := (Nat.le_log2 hx0).2 hc
  have hk2 : x.log2 < 128 := by
    have : x.log2 < 128 := (Nat.log2_lt hx0).2 (by simpa [BB] using hx)
    exact this
  have := congrArg (fun y => Nat.testBit y x.log2) h
  simp only [land_def, Nat.testBit_and, hk, himask_tb _ hk2 hk1, Bool.and_self, Nat.zero_testBit] at this
  exact absurd this (by simp)

theorem sigRef_lt (M s g Kf c a : ℕ) (hM : InvM M) (hs : s + g ≤ 7) (hK : Kf < 256) (hc : c < 256) :
    sigRef M s g Kf c a < 2 ^ 100 := by
  have h1 : ∀ b ∈ Finset.range 8, (if a < b then ln M (8 * a + b) else 0) * wv s g Kf c b ≤ 2 ^ 62 * 2 ^ 16 := by
    intro b _
    apply Nat.mul_le_mul
    · split_ifs
      · exact INF_eq ▸ hM.2 _
      · exact Nat.zero_le _
    · exact (wv_lt s g Kf c b hs hK hc).le
  calc sigRef M s g Kf c a ≤ ∑ b ∈ Finset.range 8, 2 ^ 62 * 2 ^ 16 := Finset.sum_le_sum h1
    _ = 8 * (2 ^ 62 * 2 ^ 16) := by simp
    _ < 2 ^ 100 := by decide +kernel

end Delta5.Packed
