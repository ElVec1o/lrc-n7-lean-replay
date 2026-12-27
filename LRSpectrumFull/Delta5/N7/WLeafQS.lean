import Mathlib
import LRSpectrumFull.Delta5.N7.WLeafQ

/-!
# N7.WLeafQS: soundness of the fact-per-Nat check `fkQ` (LEAN_WLEAFP3, 2026-12-26)

Part 1 (this section): base-`b` digit calculus (digits `dg b X l = X / b^l % b`, Kronecker sums, uniqueness), the
bit-mask lemmas for lane-wise tests, and the lane formula of the pair loop.  Part 2: `fkQ_sound`.
-/

namespace Delta5.N7acc.Q

/-- digit `l` of `X` in base `b` -/
def dg (b X l : ℕ) : ℕ := X / b ^ l % b

lemma dg_lt {b : ℕ} (hb : 0 < b) (X l : ℕ) : dg b X l < b := Nat.mod_lt _ hb

lemma dg_succ (b X l : ℕ) : dg b X (l + 1) = dg b (X / b) l := by
  unfold dg
  rw [pow_succ, Nat.div_div_eq_div_mul, mul_comm]

lemma sum_dg {b : ℕ} (hb : 1 < b) : ∀ (n X : ℕ), X < b ^ n → X = ∑ l ∈ Finset.range n, dg b X l * b ^ l := by
  intro n
  induction n with
  | zero => intro X hX; simp at hX; simp [hX]
  | succ n ih =>
    intro X hX
    rw [Finset.sum_range_succ']
    have h1 : X / b < b ^ n := by
      rw [Nat.div_lt_iff_lt_mul (by omega)]; rw [pow_succ] at hX; linarith
    have h2 := ih (X / b) h1
    have h3 : ∑ l ∈ Finset.range n, dg b X (l + 1) * b ^ (l + 1) = b * ∑ l ∈ Finset.range n, dg b (X / b) l * b ^ l := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro l _
      rw [dg_succ, pow_succ]; ring
    rw [h3, ← h2]
    have : dg b X 0 = X % b := by simp [dg]
    rw [this]
    simp only [pow_zero, mul_one]
    have := Nat.mod_add_div X b
    linarith

/-- uniqueness of base-`b` representations -/
lemma uniq {b : ℕ} (hb : 1 < b) : ∀ (n : ℕ) (a c : ℕ → ℕ), (∀ l < n, a l < b) → (∀ l < n, c l < b) →
    ∑ l ∈ Finset.range n, a l * b ^ l = ∑ l ∈ Finset.range n, c l * b ^ l → ∀ l < n, a l = c l := by
  intro n
  induction n with
  | zero => intro a c _ _ _ l hl; omega
  | succ n ih =>
    intro a c ha hc h l hl
    rw [Finset.sum_range_succ', Finset.sum_range_succ'] at h
    have e1 : ∀ f : ℕ → ℕ, ∑ i ∈ Finset.range n, f (i + 1) * b ^ (i + 1) = b * ∑ i ∈ Finset.range n, f (i + 1) * b ^ i := by
      intro f; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; rw [pow_succ]; ring
    rw [e1 a, e1 c] at h
    simp only [pow_zero, mul_one] at h
    have h0 : a 0 = c 0 := by
      have h1 := congrArg (· % b) h
      simp only [Nat.mul_add_mod] at h1
      rwa [Nat.mod_eq_of_lt (ha 0 (by omega)), Nat.mod_eq_of_lt (hc 0 (by omega))] at h1
    rcases Nat.eq_zero_or_pos l with rfl | hl0
    · exact h0
    · have h2 : b * ∑ i ∈ Finset.range n, a (i + 1) * b ^ i = b * ∑ i ∈ Finset.range n, c (i + 1) * b ^ i := by
        rw [h0] at h; omega
      have h3 := Nat.eq_of_mul_eq_mul_left (by omega) h2
      have := ih (fun i => a (i + 1)) (fun i => c (i + 1)) (fun i hi => ha (i + 1) (by omega)) (fun i hi => hc (i + 1) (by omega)) h3 (l - 1) (by omega)
      simpa [Nat.sub_add_cancel hl0] using this

/-- the digits of a Kronecker sum with bounded coefficients are the coefficients -/
lemma dg_of_sum {b : ℕ} (hb : 1 < b) (n : ℕ) (a : ℕ → ℕ) (ha : ∀ l < n, a l < b) :
    ∀ l < n, dg b (∑ i ∈ Finset.range n, a i * b ^ i) l = a l := by
  have hlt : ∑ i ∈ Finset.range n, a i * b ^ i < b ^ n := by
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
  have hs := sum_dg hb n _ hlt
  exact uniq hb n _ a (fun l _ => dg_lt (by omega) _ _) ha hs.symm


/-! ### lanes of a power-of-two base, bits and masks -/

/-- the number with a `1` in each of the `n` lanes of `w` bits -/
def onesN (w n : ℕ) : ℕ := ∑ l ∈ Finset.range n, (2 ^ w) ^ l

lemma onesN_eq (w n : ℕ) (hw : 1 ≤ w) : onesN w n = ((2 ^ w) ^ n - 1) / (2 ^ w - 1) := by
  unfold onesN
  rw [Nat.geomSum_eq]
  have : 2 ≤ 2 ^ w := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw
  exact this

lemma onesN_mul (w n c : ℕ) : onesN w n * c = ∑ l ∈ Finset.range n, c * (2 ^ w) ^ l := by
  unfold onesN; rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro l _; ring

lemma dg_onesN_mul (w n c : ℕ) (hw : 1 ≤ w) (hc : c < 2 ^ w) : ∀ l < n, dg (2 ^ w) (onesN w n * c) l = c := by
  rw [onesN_mul]
  have hb : 1 < 2 ^ w := by
    calc 1 < 2 := by norm_num
      _ = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw
  exact dg_of_sum hb n (fun _ => c) (fun _ _ => hc)

lemma testBit_dg (w X l i : ℕ) (hi : i < w) : (dg (2 ^ w) X l).testBit i = X.testBit (w * l + i) := by
  unfold dg
  rw [← pow_mul, Nat.testBit_mod_two_pow, ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight]
  simp [hi]

lemma testBit_pow2_sub (w k i : ℕ) (hk : k ≤ i) (hi : i < w) : (2 ^ w - 2 ^ k).testBit i = true := by
  have h : 2 ^ w - 2 ^ k = (2 ^ (w - k) - 1) * 2 ^ k := by
    rw [Nat.sub_mul, one_mul, ← pow_add, Nat.sub_add_cancel (by omega)]
  rw [h, ← Nat.shiftLeft_eq, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one]
  simp; omega

/-- a lane-wise `X & mask = 0` test gives digit bounds -/
lemma mask_lt (w n M k : ℕ) (hw : 1 ≤ w) (hM : M < 2 ^ w) (hMb : ∀ i, k ≤ i → i < w → M.testBit i = true)
    (hkw : k ≤ w) (X : ℕ) (h : X &&& (onesN w n * M) = 0) : ∀ l < n, dg (2 ^ w) X l < 2 ^ k := by
  intro l hl
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  by_cases hiw : i < w
  · rw [testBit_dg w X l i hiw]
    have h1 : (X &&& (onesN w n * M)).testBit (w * l + i) = false := by rw [h]; simp
    rw [Nat.testBit_and] at h1
    have h2 : (onesN w n * M).testBit (w * l + i) = true := by
      rw [← testBit_dg w _ l i hiw, dg_onesN_mul w n M hw hM l hl]; exact hMb i hi hiw
    rw [h2] at h1; simpa using h1
  · have : dg (2 ^ w) X l < 2 ^ w := dg_lt (by positivity) _ _
    exact Nat.testBit_lt_two_pow (lt_of_lt_of_le this (Nat.pow_le_pow_right (by norm_num) (by omega)))

/-- the set-mask test `V & (ones 2^(w-1)) = ones 2^(w-1)` gives lane values `>= 2^(w-1)` -/
lemma mask_ge (w n : ℕ) (hw : 1 ≤ w) (V : ℕ) (h : V &&& (onesN w n * 2 ^ (w - 1)) = onesN w n * 2 ^ (w - 1)) :
    ∀ l < n, 2 ^ (w - 1) ≤ dg (2 ^ w) V l := by
  intro l hl
  apply Nat.ge_two_pow_of_testBit
  have hc : 2 ^ (w - 1) < 2 ^ w := Nat.pow_lt_pow_right (by norm_num) (by omega)
  rw [testBit_dg w V l (w - 1) (by omega)]
  have h1 : (V &&& (onesN w n * 2 ^ (w - 1))).testBit (w * l + (w - 1)) = true := by
    rw [h, ← testBit_dg w _ l (w - 1) (by omega), dg_onesN_mul w n _ hw hc l hl]
    simp
  rw [Nat.testBit_and] at h1
  simp only [Bool.and_eq_true] at h1
  exact h1.1

end Delta5.N7acc.Q
