/-
  New/D/Conv25: converse half of PERFECT_A Theorem 2.5: every `a0 ∈ [a*, a**]` is a limit `a_k → a0`
  of sorted pairs with `b_k → b*` and `τ(a_k,b_k) → H` (no lonely time in `[0,H']` eventually, every `H' < H`).
-/
import LRSpectrumFull.Delta5.New.D.Ext25

open LonelyTime Filter Topology

namespace Delta5.New.D.C25

open Delta5.WorstTime Delta5.WorstTime.Mid Delta5.New.D.E25

theorem conv {δ a0 : ℝ} (h5 : 1 / 5 < δ) (h4 : δ ≤ 1 / 4)
    (h1 : astar δ ≤ a0) (h2 : a0 ≤ astar2 δ) :
    ∃ a b : ℕ → ℝ, (∀ k, 1 ≤ a k ∧ a k ≤ b k) ∧ Tendsto a atTop (𝓝 a0) ∧
      Tendsto b atTop (𝓝 (bstar δ)) ∧
      ∀ H', H' < Hmid δ → ∀ᶠ k in atTop, ∀ t, 0 ≤ t → t ≤ H' → ¬ LonelyAt δ ![a k, b k] t := by
  have hd1 : 0 < 1 - δ := by linarith
  have hδ0 : 0 < δ := by linarith
  have hbs0 : 0 < bstar δ := by unfold bstar; positivity
  set L : ℝ := (1 - δ) / (1 + δ) with hL
  set U : ℝ := (1 + δ) / (2 - δ) with hU
  have hLU : L < U := by
    rw [hL, hU, div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith
  have hU1 : U < 1 := by rw [hU, div_lt_one (by linarith)]; linarith
  have hL3 : 3 / 5 ≤ L := by rw [hL, le_div_iff₀ (by linarith)]; linarith
  have hb3 : 3 ≤ bstar δ := by
    unfold bstar; rw [le_div_iff₀ hδ0]; linarith
  set m0 : ℝ := a0 / bstar δ with hm0
  have hastar : astar δ = L * bstar δ := by
    unfold astar bstar; rw [hL]; field_simp
  have hastar2 : astar2 δ = U * bstar δ := by
    unfold astar2 bstar; rw [hU]; field_simp
  have hmL : L ≤ m0 := by rw [hm0, le_div_iff₀ hbs0]; linarith
  have hmU : m0 ≤ U := by rw [hm0, div_le_iff₀ hbs0]; linarith
  have ha0 : a0 = m0 * bstar δ := by rw [hm0]; field_simp
  set mid : ℝ := (L + U) / 2 with hmid
  -- the parameters
  set s : ℕ → ℝ := fun k => (1 / 2) * (1 / ((k : ℝ) + 1)) with hs
  have hs0 : ∀ k, 0 < s k := fun k => by simp only [hs]; positivity
  have hs1 : ∀ k, s k ≤ 1 / 2 := fun k => by
    simp only [hs]
    have : 1 / ((k : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    linarith
  have hst : Tendsto s atTop (𝓝 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (1 / 2)
    simpa [hs] using this
  set m : ℕ → ℝ := fun k => (1 - s k) * m0 + s k * mid with hm
  have hmL' : ∀ k, L < m k := fun k => by
    simp only [hm]; nlinarith [hs0 k, hs1 k]
  have hmU' : ∀ k, m k < U := fun k => by
    simp only [hm]; nlinarith [hs0 k, hs1 k]
  set b : ℕ → ℝ := fun k => (1 - δ) / (δ * (1 - s k)) with hb
  have hbk : ∀ k, bstar δ ≤ b k := fun k => by
    simp only [hb, bstar]
    rw [div_le_div_iff₀ hδ0 (by have := hs1 k; nlinarith)]
    nlinarith [mul_pos (mul_pos hd1 hδ0) (hs0 k)]
  refine ⟨fun k => b k * m k, b, fun k => ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · have := hbk k; have := hmL' k
    nlinarith
  · have := hbk k; have := hmU' k
    have : 0 < b k := lt_of_lt_of_le hbs0 (hbk k)
    nlinarith
  · have hbt : Tendsto b atTop (𝓝 (bstar δ)) := by
      have h := (tendsto_const_nhds (x := 1 - δ)).div
        (((tendsto_const_nhds (x := (1 : ℝ))).sub hst).const_mul δ) (by simp; linarith)
      simpa [hb, bstar] using h
    have hmt : Tendsto m atTop (𝓝 m0) := by
      have h := (((tendsto_const_nhds (x := (1 : ℝ))).sub hst).mul_const m0).add
        (hst.mul_const mid)
      simpa [hm] using h
    have := hbt.mul hmt
    rw [ha0, mul_comm]
    exact this
  · have h := (tendsto_const_nhds (x := 1 - δ)).div
      (((tendsto_const_nhds (x := (1 : ℝ))).sub hst).const_mul δ) (by simp; linarith)
    simpa [hb, bstar] using h
  · intro H' hH'
    have hst' : ∀ᶠ k in atTop, 0 < s k ∧ s k ≤ 1 / 2 ∧ H' < Hmid δ * (1 - s k) := by
      have hHp : 0 < Hmid δ := by unfold Hmid; positivity
      have hlim : Tendsto (fun k => Hmid δ * (1 - s k)) atTop (𝓝 (Hmid δ * (1 - 0))) :=
        ((tendsto_const_nhds.sub hst).const_mul _)
      have : ∀ᶠ k in atTop, H' < Hmid δ * (1 - s k) :=
        hlim.eventually (lt_mem_nhds (by simpa using hH'))
      filter_upwards [this] with k hk using ⟨hs0 k, hs1 k, hk⟩
    filter_upwards [hst'] with k ⟨hk0, hk1, hk2⟩
    intro t ht0 htH
    apply lower_param h5 h4 hk0 hk1 (hmL' k) (hmU' k) t ht0
    have hbk0 : 0 < b k := lt_of_lt_of_le hbs0 (hbk k)
    have hHb : Hmid δ * (1 - s k) * b k = 2 + δ := by
      simp only [hb]; unfold Hmid
      have : (1 - s k) ≠ 0 := by linarith [hs1 k]
      field_simp
    calc t * b k ≤ H' * b k := mul_le_mul_of_nonneg_right htH hbk0.le
      _ < Hmid δ * (1 - s k) * b k := mul_lt_mul_of_pos_right hk2 hbk0
      _ = 2 + δ := hHb

#print axioms conv

end Delta5.New.D.C25
