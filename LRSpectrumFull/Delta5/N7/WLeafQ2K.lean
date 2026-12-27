import Mathlib
import LRSpectrumFull.Delta5.N7.WLeafQ2J

/-!
# N7.WLeafQ2K: negated rows, the shifted cut row (LEAN_WLEAFQ2, 2026-12-26)
-/

namespace Delta5.N7acc.Q
open Delta5.N7acc

lemma dg_add_pow_low (b L x l : ℕ) (hb : 0 < b) (hl : l < L) : dg b (x + b ^ L) l = dg b x l := by
  unfold dg
  have hpl : b ^ L = b ^ l * b ^ (L - l) := by rw [← pow_add]; congr 1; omega
  have : (x + b ^ L) / b ^ l = x / b ^ l + b ^ (L - l) := by
    rw [hpl, Nat.add_mul_div_left _ _ (by positivity)]
  rw [this]
  have hd : b ∣ b ^ (L - l) := dvd_pow_self b (by omega)
  obtain ⟨c, hc⟩ := hd
  rw [hc, Nat.add_mul_mod_self_left]

lemma dg_add_pow_top (b L x : ℕ) (hb : 1 < b) (hx : x < b ^ L) : dg b (x + b ^ L) L = 1 := by
  unfold dg
  rw [Nat.add_div_right _ (by positivity), Nat.div_eq_of_lt hx]
  simp [Nat.mod_eq_of_lt hb]

lemma validRow_of_low (p : Par) (hp : PF p) (low : ℕ) (hlow : low < p.XL)
    (hl : ∀ l < p.L, dg (2 ^ p.W) low l < 2 ^ (p.BE + 1)) : ValidRow p (low + p.XL) := by
  have hB1 := base_gt_one p.W (by have := hp.hW; omega)
  refine ⟨?_, ?_, ?_⟩
  · rw [X_eq p hp]
    have h2 : 2 ≤ 2 ^ p.W := by omega
    nlinarith
  · rw [hp.hXL] at hlow ⊢; exact dg_add_pow_top _ _ _ hB1 hlow
  · intro l hll
    rw [hp.hXL, dg_add_pow_low _ _ _ _ (by positivity) hll]; exact hl l hll

/-- lanes of a `rowOKQ` row -/
lemma rowOK_lanes (p : Par) (hp : PF p) (f : ℕ) (h : rowOKQ p f = true) :
    ∀ l < p.L, dg (2 ^ p.W) f l < 2 ^ (p.BE + 1) := by
  intro l hl
  unfold rowOKQ at h
  have h' : Nat.land (Nat.mod f p.XL) p.hiG = 0 := by simpa using h
  have hMlt : 2 ^ p.W - 2 ^ (p.BE + 1) < 2 ^ p.W := Nat.sub_lt (by positivity) (by positivity)
  have := mask_lt p.W p.L (2 ^ p.W - 2 ^ (p.BE + 1)) (p.BE + 1) (by have := hp.hW; omega) hMlt
    (fun i hi hiw => testBit_pow2_sub _ _ _ hi hiw) (by have := hp.hBE; omega) (f % p.XL)
    (by have := h'; rw [hp.hhiG, hp.hones] at this; exact this) l hl
  have e : dg (2 ^ p.W) (f % p.XL) l = dg (2 ^ p.W) f l := by
    rw [hp.hXL]; exact dg_mod_pow _ _ _ _ (by positivity) hl
  rw [← e]; exact this

lemma evalRow_congr (nv : ℕ) (r1 r2 : List ℤ) (h : ∀ t < nv + 1, cf r1 t = cf r2 t) (x : ℕ → ℝ) :
    evalRow nv r1 x = evalRow nv r2 x := by
  unfold evalRow lin
  rw [h 0 (by omega)]
  congr 1
  apply Finset.sum_congr rfl
  intro v hv
  rw [h (v + 1) (by have := Finset.mem_range.1 hv; omega)]

/-- the negated row -/
theorem negRow_sem (p : Par) (hp : PF p) (f : ℕ) (hf : ∀ l < p.L, dg (2 ^ p.W) f l < 2 ^ (p.BE + 1))
    (hok : rowOKQ p (negRowQ p f) = true) :
    ValidRow p (negRowQ p f) ∧ ∀ x, evalRow (p.L - 1) (decRow p (negRowQ p f)) x = - evalRow (p.L - 1) (decRow p f) x := by
  obtain ⟨hd, hlt, hle⟩ := negRow_dg p hp f hf
  have hnf : negRowQ p f = (p.b2ones - f % p.XL) + p.XL := rfl
  have e2 : ∀ l < p.L, dg (2 ^ p.W) (negRowQ p f) l = dg (2 ^ p.W) (p.b2ones - f % p.XL) l := by
    intro l hl; rw [hnf, hp.hXL]; exact dg_add_pow_low _ _ _ _ (by positivity) hl
  have hLow : ∀ l < p.L, dg (2 ^ p.W) (p.b2ones - f % p.XL) l < 2 ^ (p.BE + 1) := by
    intro l hl
    have := rowOK_lanes p hp _ hok l hl
    rw [e2 l hl] at this; exact this
  refine ⟨?_, ?_⟩
  · rw [hnf]; exact validRow_of_low p hp _ hlt hLow
  · intro x
    have hL1 := hp.hL1
    have hbe : (p.beta : ℤ) * 2 = ((2 ^ (p.BE + 1) : ℕ) : ℤ) := by rw [hp.hbeta, pow_succ]; push_cast; ring
    have key : ∀ t < p.L - 1 + 1, cf (decRow p (negRowQ p f)) t = cf (rneg (p.L - 1) (decRow p f)) t := by
      intro t ht
      have htl : t < p.L := by omega
      rw [cf_decRow p _ t htl, e2 t htl, hd t htl]
      have hmk : cf (rneg (p.L - 1) (decRow p f)) t = - cf (decRow p f) t := by
        unfold rneg; exact cf_mk _ _ _ ht
      rw [hmk, cf_decRow p _ t htl]
      have hle' := (hf t htl).le
      have : (((2 ^ (p.BE + 1) - dg (2 ^ p.W) f t : ℕ)) : ℤ) = ((2 ^ (p.BE + 1) : ℕ) : ℤ) - (dg (2 ^ p.W) f t : ℤ) := by
        push_cast [Nat.cast_sub hle']; ring
      rw [this]; push_cast at hbe ⊢; linarith
    rw [evalRow_congr _ _ _ key x, eval_rneg]

end Delta5.N7acc.Q
