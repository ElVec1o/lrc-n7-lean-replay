/-
  WorstTime/Check: the certificate stream interpreter and its soundness.
-/
import LRSpectrumFull.Delta5.WorstTime.Zone

open LonelyTime

namespace Delta5.WorstTime.Zone

theorem good_of_icc {δ u : ℝ} (n : ℤ) (h1 : (n : ℝ) + δ ≤ u) (h2 : u ≤ n + 1 - δ) : Good δ u := by
  unfold Good
  set k := round u with hk
  rcases le_or_gt k n with hkn | hkn
  · have : (k : ℝ) ≤ n := by exact_mod_cast hkn
    have := le_abs_self (u - k)
    linarith
  · have : (n : ℝ) + 1 ≤ k := by exact_mod_cast hkn
    have := neg_le_abs (u - k)
    linarith

theorem getD_zero_eq_headD (key : List ℕ) : key.getD 0 0 = key.headD 0 := by
  cases key <;> simp

theorem leB_real {a b : Bd} {x y : ℝ} (hy : 0 < y) (hs : a.sat x y) (hle : leB a b = true) (hbq : 0 < b.q) :
    x * b.q ≤ b.p * y := by
  unfold leB at hle
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hle
  obtain ⟨hp, hle⟩ := hle
  obtain ⟨hqa, hw⟩ := Bd.sat_weak hs hp
  have hqa' : (0 : ℝ) < a.q := by exact_mod_cast hqa
  have hle' : (a.p : ℝ) * b.q ≤ b.p * a.q := by exact_mod_cast hle
  have hbq' : (0 : ℝ) < b.q := by exact_mod_cast hbq
  have h1 : x * a.q * b.q ≤ a.p * y * b.q := mul_le_mul_of_nonneg_right hw hbq'.le
  have h2 : (a.p : ℝ) * b.q * y ≤ b.p * a.q * y := mul_le_mul_of_nonneg_right hle' hy.le
  have h3 : (x * b.q) * a.q ≤ (b.p * y) * a.q := by nlinarith
  exact le_of_mul_le_mul_right h3 hqa'

def Hit (pr : Params) (z : ℕ → ℝ) : Prop :=
  ∃ t : ℝ, 0 ≤ t ∧ t ≤ (pr.hn : ℝ) / pr.hd ∧ Good ((pr.P : ℝ) / pr.D) t ∧
    ∀ i, 1 ≤ i → i < pr.n → Good ((pr.P : ℝ) / pr.D) (t * z i)

theorem leaf_sound (pr : Params) (hok : pr.Ok) (z : ℕ → ℝ) (hpos : ∀ a < pr.n, 0 < z a) (hz0 : z 0 = 1)
    (key : List ℕ) (hkey : key.headD 0 < pr.rounds) (M : List Bd) (hV : Valid pr.n z M)
    (hl : leafOK pr key M = true) : Hit pr z := by
  obtain ⟨hP, h2P, hhd, hrounds, hH1, hH2⟩ := hok
  have hDpos : 0 < pr.D := by omega
  have hD' : (0 : ℝ) < pr.D := by exact_mod_cast hDpos
  have hhd' : (0 : ℝ) < pr.hd := by exact_mod_cast hhd
  have hn0 : 0 < pr.n := by unfold Params.n; omega
  set r := key.headD 0 with hr
  -- real bounds
  let lo : ℕ → ℝ := fun j => ((pr.D * key.getD j 0 + pr.P : ℕ) : ℝ) / pr.D
  let up : ℕ → ℝ := fun i => if i = 0 ∧ r + 1 = pr.rounds then (pr.hn : ℝ) / pr.hd
    else ((pr.D * (key.getD i 0 + 1) - pr.P : ℕ) : ℝ) / pr.D
  have hlo : ∀ j, lo j = (key.getD j 0 : ℝ) + (pr.P : ℝ) / pr.D := by
    intro j; simp only [lo]; push_cast; field_simp
  have hup_ne : ∀ i, ¬ (i = 0 ∧ r + 1 = pr.rounds) → up i = (key.getD i 0 : ℝ) + 1 - (pr.P : ℝ) / pr.D := by
    intro i hi
    simp only [up, if_neg hi]
    have hsub : pr.P ≤ pr.D * (key.getD i 0 + 1) := by nlinarith
    rw [Nat.cast_sub hsub]; push_cast; field_simp
  -- the cell inequalities
  have hc : ∀ i < pr.n, ∀ j < pr.n, i ≠ j → z i * lo j ≤ up i * z j := by
    intro i hi j hj hij
    have hleaf : leB (getB pr.n M i j) (cellB pr key i j) = true := by
      unfold leafOK at hl
      rw [List.all_eq_true] at hl
      have := hl i (List.mem_range.2 hi)
      rw [List.all_eq_true] at this
      have := this j (List.mem_range.2 hj)
      simpa [hij] using this
    have hs := hV i j hi hj
    by_cases hcase : i = 0 ∧ r + 1 = pr.rounds
    · have hcb : cellB pr key i j = ⟨pr.hn * pr.D, pr.hd * (pr.D * key.getD j 0 + pr.P), false⟩ := by
        unfold cellB; rw [if_pos (by simpa [hr] using hcase)]
      rw [hcb] at hleaf
      have hq : 0 < pr.hd * (pr.D * key.getD j 0 + pr.P) := Nat.mul_pos hhd (by omega)
      have := leB_real (hpos j hj) hs hleaf hq
      simp only [up, if_pos hcase, lo]
      push_cast at this ⊢
      calc z i * ((pr.D * (key.getD j 0 : ℝ) + pr.P) / pr.D)
          = (z i * (pr.hd * (pr.D * key.getD j 0 + pr.P))) / (pr.hd * pr.D) := by
            field_simp
        _ ≤ (pr.hn * pr.D * z j) / (pr.hd * pr.D) := by
            apply div_le_div_of_nonneg_right _ (by positivity)
            linarith
        _ = pr.hn / pr.hd * z j := by field_simp
    · have hcb : cellB pr key i j = ⟨pr.D * (key.getD i 0 + 1) - pr.P, pr.D * key.getD j 0 + pr.P, false⟩ := by
        unfold cellB; rw [if_neg (by simpa [hr] using hcase)]
      rw [hcb] at hleaf
      have hq : 0 < pr.D * key.getD j 0 + pr.P := by omega
      have := leB_real (hpos j hj) hs hleaf hq
      have hsub : pr.P ≤ pr.D * (key.getD i 0 + 1) := by nlinarith
      simp only [up, if_neg hcase, lo]
      rw [Nat.cast_sub hsub] at this ⊢
      push_cast at this ⊢
      calc z i * ((pr.D * (key.getD j 0 : ℝ) + pr.P) / pr.D)
          = (z i * (pr.D * key.getD j 0 + pr.P)) / pr.D := by ring
        _ ≤ ((pr.D * (key.getD i 0 + 1) - pr.P) * z j) / pr.D := by
            apply div_le_div_of_nonneg_right _ hD'.le
            linarith
        _ = (pr.D * (key.getD i 0 + 1) - pr.P) / pr.D * z j := by ring
  -- lo ≤ up
  have hlu : ∀ i < pr.n, lo i ≤ up i := by
    intro i hi
    by_cases hcase : i = 0 ∧ r + 1 = pr.rounds
    · simp only [up, if_pos hcase, lo]
      obtain ⟨hi0, hr1⟩ := hcase
      subst hi0
      rw [getD_zero_eq_headD, ← hr]
      rw [div_le_div_iff₀ hD' hhd']
      have : r = pr.rounds - 1 := by omega
      rw [this] at *
      have h := hH1
      push_cast
      exact_mod_cast (by nlinarith : (pr.D * (pr.rounds - 1) + pr.P) * pr.hd ≤ pr.hn * pr.D)
    · simp only [up, if_neg hcase, lo]
      apply div_le_div_of_nonneg_right _ hD'.le
      have hsub : pr.P ≤ pr.D * (key.getD i 0 + 1) := by nlinarith
      rw [Nat.cast_sub hsub]
      have : (pr.D * key.getD i 0 + pr.P : ℕ) + pr.P ≤ pr.D * (key.getD i 0 + 1) := by
        rw [Nat.mul_add]; omega
      have : ((pr.D * key.getD i 0 + pr.P : ℕ) : ℝ) + pr.P ≤ ((pr.D * (key.getD i 0 + 1) : ℕ) : ℝ) := by
        exact_mod_cast this
      push_cast at this ⊢
      linarith
  obtain ⟨t, ht⟩ := cell_exists hn0 z lo up hpos hlu hc
  have hz0pos := hpos 0 hn0
  obtain ⟨ht0lo, ht0up⟩ := ht 0 hn0
  rw [hz0, mul_one] at ht0lo ht0up
  have hlo0 : lo 0 = (r : ℝ) + (pr.P : ℝ) / pr.D := by rw [hlo, getD_zero_eq_headD]
  have hδ : 0 < (pr.P : ℝ) / pr.D := by positivity
  have hδ2 : (pr.P : ℝ) / pr.D ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hD' (by norm_num)]
    have : (2 * pr.P : ℕ) ≤ pr.D := h2P
    have : ((2 * pr.P : ℕ) : ℝ) ≤ pr.D := by exact_mod_cast this
    push_cast at this; linarith
  -- upper bound of the base window
  have hup0 : up 0 ≤ (r : ℝ) + 1 - (pr.P : ℝ) / pr.D := by
    by_cases hcase : 0 = 0 ∧ r + 1 = pr.rounds
    · simp only [up, if_pos hcase]
      rw [div_le_iff₀ hhd']
      have hr1 : r + 1 = pr.rounds := hcase.2
      have h3 : ((pr.hn * pr.D : ℕ) : ℝ) ≤ ((pr.hd * (pr.D * pr.rounds - pr.P) : ℕ) : ℝ) := by exact_mod_cast hH2
      have hsub : pr.P ≤ pr.D * pr.rounds := by nlinarith
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hsub, Nat.cast_mul] at h3
      have hrr : (pr.rounds : ℝ) = r + 1 := by rw [← hr1]; push_cast; ring
      rw [hrr] at h3
      have : (pr.hn : ℝ) ≤ pr.hd * ((r + 1) - pr.P / pr.D) := by
        have h4 : (pr.hn : ℝ) * pr.D ≤ pr.hd * (pr.D * (r + 1) - pr.P) := h3
        rw [show (pr.hd : ℝ) * ((r + 1) - pr.P / pr.D) = pr.hd * (pr.D * (r + 1) - pr.P) / pr.D by field_simp]
        rw [le_div_iff₀ hD']; exact h4
      linarith
    · rw [hup_ne 0 hcase, getD_zero_eq_headD]
  have hup0' : up 0 ≤ (pr.hn : ℝ) / pr.hd := by
    by_cases hcase : 0 = 0 ∧ r + 1 = pr.rounds
    · simp only [up, if_pos hcase]; exact le_refl _
    · rw [hup_ne 0 hcase, getD_zero_eq_headD]
      have hr2 : r + 1 < pr.rounds := by
        have : ¬ r + 1 = pr.rounds := fun h => hcase ⟨rfl, h⟩
        omega
      have h1 : pr.hd * (pr.D * (r + 1)) ≤ pr.hn * pr.D := by
        have : r + 1 ≤ pr.rounds - 1 := by omega
        have h2 : pr.D * (r + 1) ≤ pr.D * (pr.rounds - 1) := Nat.mul_le_mul_left _ this
        calc pr.hd * (pr.D * (r + 1)) ≤ pr.hd * (pr.D * (pr.rounds - 1) + pr.P) := by
              apply Nat.mul_le_mul_left; omega
          _ ≤ pr.hn * pr.D := hH1
      have h1' : (pr.hd : ℝ) * (pr.D * (r + 1)) ≤ pr.hn * pr.D := by exact_mod_cast h1
      rw [le_div_iff₀ hhd']
      have : ((r : ℝ) + 1 - pr.P / pr.D) * pr.hd ≤ (r + 1) * pr.hd := by nlinarith
      have h5 : ((r : ℝ) + 1) * pr.hd ≤ pr.hn := by
        have : ((r : ℝ) + 1) * pr.hd * pr.D ≤ pr.hn * pr.D := by nlinarith
        exact le_of_mul_le_mul_right this hD'
      linarith
  refine ⟨t, by linarith, by linarith, ?_, ?_⟩
  · exact good_of_icc (r : ℤ) (by push_cast; linarith) (by push_cast; linarith)
  · intro i hi1 hi
    obtain ⟨hlo', hup'⟩ := ht i hi
    have hne : ¬ (i = 0 ∧ r + 1 = pr.rounds) := fun h => by omega
    rw [hup_ne i hne] at hup'
    rw [hlo] at hlo'
    exact good_of_icc (key.getD i 0 : ℤ) (by push_cast; linarith) (by push_cast; linarith)

end Delta5.WorstTime.Zone
