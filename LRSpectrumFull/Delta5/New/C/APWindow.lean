/-
  Delta5/New/C/APWindow: ROUND7/WOW_D/PROOFS.md, Proposition 2a (the arithmetic progression kills
  every FAT window [1, T] with T < 2d/(d+2)).  Self-refereed only (WOW_D sec. 8), no second reader.
  Written 2026-12-25 by the LEAN_NEW_C seat, NOT YET COMPILED.

  Net form (equivalent to "maxgap(sX) ≤ s/d", WOW_D 1a): for X = {0, 1/d, ..., (d-1)/d} and
  s ≥ 1, every point c of the circle is within s/(2d) of some s·j/d.  If moreover s < 2d/(d+2),
  then s/(2d) < δ_d = 1/(d+2): no open arc of length 2δ_d is free, i.e. FAT fails at every such s.
  * `ap_net`     the net bound (needs only d ≥ 1, s ≥ 1).
  * `ap_not_fat` the strict form below δ_d.
  The d = 7..12 and d = 40 EXACT rows of WOW_D sec. 2 are statements over every real s in [1,2] and
  cannot be closed by `decide`; they are NOT formalised (see REPORT.md).

  Imports: LRSpectrumFull.Delta5.ThmK (for `Delta5.nd_le_abs_sub`; olean present).
-/
import LRSpectrumFull.Delta5.ThmK

open CoveringAtInfinity

namespace Delta5.NewC

/-- **Proposition 2a, net form.** -/
theorem ap_net {d : ℕ} (hd : 1 ≤ d) {s : ℝ} (hs : 1 ≤ s) (c : ℝ) :
    ∃ j : ℕ, j < d ∧ nd (s * ((j : ℝ) / d) - c) ≤ s / (2 * d) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hdne : (d : ℝ) ≠ 0 := hd'.ne'
  have hα0 : 0 < s / d := div_pos (by linarith) hd'
  have hαne : s / d ≠ 0 := hα0.ne'
  have hdα : (d : ℝ) * (s / d) = s := by field_simp
  have hhalf : s / (2 * d) = (s / d) / 2 := by ring
  rw [hhalf]
  have hy0 : 0 ≤ Int.fract c := Int.fract_nonneg c
  have hy1 : Int.fract c < 1 := Int.fract_lt_one c
  have hc' : (⌊c⌋ : ℝ) = c - Int.fract c := by rw [← Int.self_sub_floor]; ring
  have hpos : 0 ≤ Int.fract c / (s / d) + 1 / 2 := by positivity
  have hfl1 : ((⌊Int.fract c / (s / d) + 1 / 2⌋₊ : ℕ) : ℝ) ≤ Int.fract c / (s / d) + 1 / 2 :=
    Nat.floor_le hpos
  have hfl2 : Int.fract c / (s / d) + 1 / 2 < ((⌊Int.fract c / (s / d) + 1 / 2⌋₊ : ℕ) : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have hyα : Int.fract c / (s / d) * (s / d) = Int.fract c := by field_simp
  have e1 : ((⌊Int.fract c / (s / d) + 1 / 2⌋₊ : ℕ) : ℝ) * (s / d) ≤
      Int.fract c + 1 / 2 * (s / d) := by
    have := mul_le_mul_of_nonneg_right hfl1 hα0.le
    rw [add_mul, hyα] at this
    exact this
  have e2 : Int.fract c + 1 / 2 * (s / d) <
      ((⌊Int.fract c / (s / d) + 1 / 2⌋₊ : ℕ) : ℝ) * (s / d) + s / d := by
    have := mul_lt_mul_of_pos_right hfl2 hα0
    rw [add_mul, hyα, add_mul, one_mul] at this
    exact this
  by_cases hj : ⌊Int.fract c / (s / d) + 1 / 2⌋₊ < d
  · refine ⟨⌊Int.fract c / (s / d) + 1 / 2⌋₊, hj, ?_⟩
    have hk := nd_le_abs_sub (s * (((⌊Int.fract c / (s / d) + 1 / 2⌋₊ : ℕ) : ℝ) / d) - c) (-⌊c⌋)
    have heq : s * (((⌊Int.fract c / (s / d) + 1 / 2⌋₊ : ℕ) : ℝ) / d) - c - ((-⌊c⌋ : ℤ) : ℝ)
        = ((⌊Int.fract c / (s / d) + 1 / 2⌋₊ : ℕ) : ℝ) * (s / d) - Int.fract c := by
      push_cast
      rw [hc']
      ring
    rw [heq] at hk
    refine le_trans hk (abs_le.2 ⟨?_, ?_⟩) <;> linarith
  · push_neg at hj
    refine ⟨0, by omega, ?_⟩
    have hk := nd_le_abs_sub (s * (((0 : ℕ) : ℝ) / d) - c) (-(⌊c⌋ + 1))
    have heq : s * (((0 : ℕ) : ℝ) / d) - c - ((-(⌊c⌋ + 1) : ℤ) : ℝ) = 1 - Int.fract c := by
      push_cast
      rw [hc']
      ring
    have h1y : 0 ≤ 1 - Int.fract c := by linarith
    rw [heq, abs_of_nonneg h1y] at hk
    have hdj : (d : ℝ) ≤ ((⌊Int.fract c / (s / d) + 1 / 2⌋₊ : ℕ) : ℝ) := by exact_mod_cast hj
    have hm : (d : ℝ) * (s / d) ≤ ((⌊Int.fract c / (s / d) + 1 / 2⌋₊ : ℕ) : ℝ) * (s / d) :=
      mul_le_mul_of_nonneg_right hdj hα0.le
    linarith

/-- **Proposition 2a, strict form**: for `1 ≤ s < 2d/(d+2)` every point is closer than `δ_d`
to a point of `sX`, so FAT fails at `s`. -/
theorem ap_not_fat {d : ℕ} (hd : 1 ≤ d) {s : ℝ} (hs : 1 ≤ s) (hs2 : s < 2 * d / (d + 2)) (c : ℝ) :
    ∃ j : ℕ, j < d ∧ nd (s * ((j : ℝ) / d) - c) < delta d := by
  obtain ⟨j, hj, h⟩ := ap_net hd hs c
  refine ⟨j, hj, lt_of_le_of_lt h ?_⟩
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  rw [lt_div_iff₀ (by positivity)] at hs2
  unfold delta
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith

end Delta5.NewC
