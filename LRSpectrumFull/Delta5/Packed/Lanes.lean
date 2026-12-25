import Mathlib
import LRSpectrumFull.Delta5.Packed.Core

/-!
# Packed.Lanes: lane algebra for the packed checker

A natural number is read as lanes of 128 bits: `ln X l = X / 2^(128 l) % 2^128`; `pk f n = Σ_{l<n} f l 2^(128 l)`.
The lemmas say which whole-number operations act lane by lane (no carry between lanes).
-/

namespace Delta5.Packed

abbrev BB : ℕ := 2 ^ 128

theorem BB_pos : 0 < BB := by positivity
theorem BBpow_pos (n : ℕ) : 0 < BB ^ n := pow_pos BB_pos n
theorem BBpow_eq (n : ℕ) : BB ^ n = 2 ^ (128 * n) := by rw [BB, ← pow_mul]

/-- lane `l` -/
def ln (X l : ℕ) : ℕ := X / BB ^ l % BB

/-- the packed number with lanes `f 0, ..., f (n-1)` -/
def pk (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => pk f n + f n * BB ^ n

theorem ln_lt (X l : ℕ) : ln X l < BB := Nat.mod_lt _ BB_pos

theorem pk_congr {f g : ℕ → ℕ} : ∀ n, (∀ l, l < n → f l = g l) → pk f n = pk g n
  | 0, _ => rfl
  | n + 1, h => by
    simp only [pk]; rw [pk_congr n (fun l hl => h l (by omega)), h n (by omega)]

theorem pk_lt {f : ℕ → ℕ} : ∀ n, (∀ l, l < n → f l < BB) → pk f n < BB ^ n
  | 0, _ => by simp [pk]
  | n + 1, h => by
    have h1 := pk_lt n (fun l hl => h l (by omega))
    have h2 := h n (by omega)
    simp only [pk, pow_succ]
    calc pk f n + f n * BB ^ n < BB ^ n + f n * BB ^ n := Nat.add_lt_add_right h1 _
      _ = (f n + 1) * BB ^ n := by ring
      _ ≤ BB * BB ^ n := Nat.mul_le_mul_right _ h2
      _ = BB ^ n * BB := by ring

theorem ln_add_mul (n x y l : ℕ) (hx : x < BB ^ n) :
    ln (x + y * BB ^ n) l = if l < n then ln x l else ln y (l - n) := by
  unfold ln
  split_ifs with hl
  · obtain ⟨m, rfl⟩ : ∃ m, n = l + 1 + m := ⟨n - l - 1, by omega⟩
    have e : x + y * BB ^ (l + 1 + m) = x + BB ^ l * (BB * (BB ^ m * y)) := by ring
    rw [e, Nat.add_mul_div_left _ _ (BBpow_pos l), Nat.add_mul_mod_self_left]
  · obtain ⟨m, rfl⟩ : ∃ m, l = n + m := ⟨l - n, by omega⟩
    rw [show n + m - n = m by omega, pow_add, ← Nat.div_div_eq_div_mul]
    rw [show x + y * BB ^ n = x + BB ^ n * y by ring, Nat.add_mul_div_left _ _ (BBpow_pos n),
      Nat.div_eq_of_lt hx, zero_add]

theorem ln_pk {f : ℕ → ℕ} : ∀ n, (∀ l, l < n → f l < BB) → ∀ l, ln (pk f n) l = if l < n then f l else 0
  | 0, _, l => by simp [pk, ln]
  | n + 1, h, l => by
    simp only [pk]
    rw [ln_add_mul n _ _ l (pk_lt n (fun k hk => h k (by omega)))]
    split_ifs with h1 h2 h2
    · rw [ln_pk n (fun k hk => h k (by omega)) l, if_pos h1]
    · omega
    · have : l = n := by omega
      subst this; simp [ln, Nat.mod_eq_of_lt (h l (by omega))]
    · unfold ln
      obtain ⟨m, hm⟩ : ∃ m, l - n = m + 1 := ⟨l - n - 1, by omega⟩
      rw [hm, pow_succ, ← Nat.div_div_eq_div_mul, Nat.div_eq_of_lt (lt_of_le_of_lt (Nat.div_le_self _ _) (h n (by omega)))]; simp

theorem ln_pk_of_lt {f : ℕ → ℕ} {n : ℕ} (h : ∀ l, l < n → f l < BB) {l : ℕ} (hl : l < n) :
    ln (pk f n) l = f l := by rw [ln_pk n h l, if_pos hl]

theorem pk_ln_mod (X : ℕ) : ∀ n, pk (ln X) n = X % BB ^ n
  | 0 => by simp [pk, Nat.mod_one]
  | n + 1 => by
    rw [pk, pk_ln_mod X n, Nat.mod_pow_succ]; unfold ln; ring

theorem pk_ln {X n : ℕ} (h : X < BB ^ n) : pk (ln X) n = X := by rw [pk_ln_mod, Nat.mod_eq_of_lt h]

theorem ln_zero_of_lt {X n l : ℕ} (h : X < BB ^ n) (hl : n ≤ l) : ln X l = 0 := by
  unfold ln
  rw [Nat.div_eq_of_lt (lt_of_lt_of_le h (Nat.pow_le_pow_right BB_pos hl))]; rfl

/-! ## arithmetic, lane by lane -/

theorem pk_add (f g : ℕ → ℕ) : ∀ n, pk f n + pk g n = pk (fun l => f l + g l) n
  | 0 => rfl
  | n + 1 => by simp only [pk]; rw [← pk_add f g n]; ring

theorem pk_mul (f : ℕ → ℕ) (c : ℕ) : ∀ n, pk f n * c = pk (fun l => f l * c) n
  | 0 => by simp [pk]
  | n + 1 => by simp only [pk]; rw [← pk_mul f c n]; ring

theorem pk_sub {f g : ℕ → ℕ} (n : ℕ) (h : ∀ l, l < n → g l ≤ f l) :
    pk f n - pk g n = pk (fun l => f l - g l) n := by
  have e : pk g n + pk (fun l => f l - g l) n = pk f n := by
    rw [pk_add]; exact pk_congr n (fun l hl => by have := h l hl; omega)
  omega

theorem pk_zero (n : ℕ) : pk (fun _ => 0) n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [pk, ih]

theorem pk_sum_range (f : ℕ → ℕ) (n : ℕ) : pk f n = ∑ l ∈ Finset.range n, f l * BB ^ l := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pk, ih, Finset.sum_range_succ]

/-- extending with zero lanes -/
theorem pk_extend {f : ℕ → ℕ} {n m : ℕ} (hnm : n ≤ m) (h0 : ∀ l, n ≤ l → l < m → f l = 0) : pk f m = pk f n := by
  obtain ⟨k, rfl⟩ : ∃ k, m = n + k := ⟨m - n, by omega⟩
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show n + (k + 1) = (n + k) + 1 by omega, pk, h0 (n + k) (by omega) (by omega), zero_mul, add_zero]
    exact ih (by omega) (fun l h1 h2 => h0 l h1 (by omega))

/-! ## bitwise, lane by lane -/

theorem land_def (a b : ℕ) : Nat.land a b = a &&& b := rfl
theorem lor_def (a b : ℕ) : Nat.lor a b = a ||| b := rfl
theorem shr_def (a b : ℕ) : Nat.shiftRight a b = a >>> b := rfl
theorem shl_def (a b : ℕ) : Nat.shiftLeft a b = a <<< b := rfl

theorem ln_eq_mod (X l : ℕ) : ln X l = X / 2 ^ (128 * l) % 2 ^ 128 := by unfold ln; rw [BBpow_eq]

theorem testBit_ln (X l i : ℕ) : (ln X l).testBit i = (decide (i < 128) && X.testBit (i + 128 * l)) := by
  rw [ln_eq_mod, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]

theorem ln_land (X Y l : ℕ) : ln (Nat.land X Y) l = Nat.land (ln X l) (ln Y l) := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [land_def, land_def, Nat.testBit_and, testBit_ln, testBit_ln, testBit_ln, Nat.testBit_and]
  cases decide (i < 128) <;> simp

theorem ln_lor (X Y l : ℕ) : ln (Nat.lor X Y) l = Nat.lor (ln X l) (ln Y l) := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [lor_def, lor_def, Nat.testBit_or, testBit_ln, testBit_ln, testBit_ln, Nat.testBit_or]
  cases decide (i < 128) <;> simp

theorem ln_shr (X k l : ℕ) : ln (Nat.shiftRight X (128 * k)) l = ln X (l + k) := by
  unfold ln
  rw [shr_def, Nat.shiftRight_eq_div_pow, ← BBpow_eq, Nat.div_div_eq_div_mul, ← pow_add, add_comm k l]

theorem ln_shl (X k l : ℕ) : ln (Nat.shiftLeft X (128 * k)) l = if k ≤ l then ln X (l - k) else 0 := by
  rw [shl_def, Nat.shiftLeft_eq, ← BBpow_eq]
  have := ln_add_mul k 0 X l (BBpow_pos k)
  rw [zero_add] at this
  rw [this]
  split_ifs with h1 h2 h2
  · omega
  · simp [ln]
  · rfl
  · omega

theorem land_le_right (a b : ℕ) : Nat.land a b ≤ b := by rw [land_def]; exact Nat.and_le_right
theorem land_le_left (a b : ℕ) : Nat.land a b ≤ a := by rw [land_def]; exact Nat.and_le_left

/-- a number below `BB^n` is the pack of its lanes -/
theorem eq_pk {X n : ℕ} (h : X < BB ^ n) : X = pk (ln X) n := (pk_ln h).symm

/-- `x &&& 2^127` for `x < 2^128` -/
theorem land_H (x : ℕ) (hx : x < BB) : Nat.land x H = if H ≤ x then H else 0 := by
  have hH : H = 2 ^ 127 := by decide +kernel
  rw [hH, land_def]
  have hq : x / 2 ^ 127 < 2 := by rw [Nat.div_lt_iff_lt_mul (by positivity)]; simpa [BB, pow_succ] using hx
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_and]
  by_cases hi : i = 127
  · subst hi
    rw [Nat.testBit_eq_decide_div_mod_eq (x := x)]
    split_ifs with h
    · have h1 : x / 2 ^ 127 = 1 := by
        have := Nat.div_pos h (by positivity : 0 < 2 ^ 127); omega
      rw [h1, Nat.testBit_two_pow_self]; simp
    · have h1 : x / 2 ^ 127 = 0 := Nat.div_eq_of_lt (by omega)
      rw [h1]; simp
  · rw [Nat.testBit_two_pow, decide_eq_false (by omega), Bool.and_false]
    split_ifs
    · rw [Nat.testBit_two_pow, decide_eq_false (by omega)]
    · simp

end Delta5.Packed
