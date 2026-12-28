import Mathlib
import LRSpectrumFull.Delta5.N7.WLeafR

/-!
# N7.WLeafRS0: support lemmas for the soundness of the lemma-leaf walker (K7_AB_LEAN, 2026-12-27)

WRITTEN, NOT COMPILED (seat K7_AB_LEAN; the user gives the compile go).  Mathlib + WLeafR (hence WLeafQ3C) only.

Contents:
* the zero row (slot 0 of `rowK`): validity and value `0`;
* `rowK_ok`: a slot with `rowK >= XL` is a valid table row, nonnegative on every cell contained in the cell of `K`;
* `fkQ_row`, `fkQ_empty`: byproducts of the check `fkQ` (lane bound of the lemma row, empty-cell certificates);
* `KOK p T K`: the invariant of the lemma stack;
* `lemR_ok`: the lemma step preserves `KOK`;
* `sum3_lanes`, `evalRow_add3`: three table rows summing (as natural numbers) to a facet row plus twice the zero row
  add up lane by lane, hence as affine forms.
No sorry, no axiom, no native_decide.
-/

namespace Delta5.N7acc.Q
open Delta5.N7acc

/-! ### 1. the zero row -/

lemma beta_lt_B (p : Par) (hp : PF p) : p.beta < 2 ^ p.W := by
  rw [hp.hbeta]; exact Nat.pow_lt_pow_right (by norm_num) (by have := hp.hBE; omega)

lemma beta_lt_M (p : Par) (hp : PF p) : p.beta < 2 ^ (p.BE + 1) := by
  rw [hp.hbeta]; exact Nat.pow_lt_pow_right (by norm_num) (by omega)

lemma bones_eq (p : Par) (hp : PF p) : p.bones = onesN p.W p.L * p.beta := by
  rw [hp.hbones, hp.hones, Nat.mul_comm]

lemma bones_lt (p : Par) (hp : PF p) : p.bones < p.XL := by
  have hB1 := base_gt_one p.W (by have := hp.hW; omega)
  rw [bones_eq p hp, onesN_mul, hp.hXL]
  exact kron_lt hB1 p.L (fun _ => p.beta) (fun _ _ => beta_lt_B p hp)

lemma dg_bones (p : Par) (hp : PF p) : ∀ l < p.L, dg (2 ^ p.W) p.bones l = p.beta := by
  rw [bones_eq p hp]
  exact dg_onesN_mul p.W p.L p.beta (by have := hp.hW; omega) (beta_lt_B p hp)

/-- slot 0 of `rowK`: all lanes `beta` (coefficient 0), extra lane 1 -/
lemma validRow_zero (p : Par) (hp : PF p) : ValidRow p (p.bones + p.XL) :=
  validRow_of_low p hp p.bones (bones_lt p hp)
    (fun l hl => by rw [dg_bones p hp l hl]; exact beta_lt_M p hp)

lemma dg_zero_row (p : Par) (hp : PF p) : ∀ l < p.L, dg (2 ^ p.W) (p.bones + p.XL) l = p.beta := by
  intro l hl
  rw [hp.hXL, dg_add_pow_low _ _ _ _ (by positivity) hl]
  exact dg_bones p hp l hl

lemma eval_zero_row (p : Par) (hp : PF p) (x : ℕ → ℝ) :
    evalRow (p.L - 1) (decRow p (p.bones + p.XL)) x = 0 := by
  have hL1 := hp.hL1
  have key : ∀ t < p.L - 1 + 1, cf (decRow p (p.bones + p.XL)) t = cf [] t := by
    intro t ht
    have htl : t < p.L := by omega
    rw [cf_decRow p _ t htl, dg_zero_row p hp t htl, cf_nil]
    simp
  rw [evalRow_congr _ _ _ key x]
  exact evalRow_nil _ x

/-! ### 2. a slot of the lemma stack -/

/-- the lemma stack `K` is a table: valid, and every row is `>= 0` on the cell `T` -/
def KOK (p : Par) (T K : ℕ) : Prop :=
  ValidT p K ∧ ∀ x, Box x → CellT p T x → CellT p K x

lemma validT_zero (p : Par) : ValidT p 0 := by
  intro i; left; simp [dgT, dg]

lemma kok_zero (p : Par) (T : ℕ) : KOK p T 0 := by
  refine ⟨validT_zero p, fun x _ _ => ?_⟩
  intro i hi
  simp [dgT, dg] at hi

lemma kok_cut (p : Par) (hp : PF p) (T K r : ℕ) (hr : ValidRow p r) (hK : KOK p T K) :
    KOK p (cutRow p T r) K :=
  ⟨hK.1, fun x hx hc => hK.2 x hx ((cellT_cut p hp T r hr x).1 hc).1⟩

lemma rowK_ok (p : Par) (hp : PF p) (K : ℕ) (hK : ValidT p K) (s : ℕ) (hge : p.XL ≤ rowK p K s) :
    ValidRow p (rowK p K s) ∧
      ∀ x, Box x → CellT p K x → 0 ≤ evalRow (p.L - 1) (decRow p (rowK p K s)) x := by
  by_cases hs : Nat.beq s 0 = true
  · have e : rowK p K s = p.bones + p.XL := by
      unfold rowK; rw [if_pos hs] <;> rfl
    rw [e]
    exact ⟨validRow_zero p hp, fun x _ _ => le_of_eq (eval_zero_row p hp x).symm⟩
  · have e : rowK p K s = dgT p K (Nat.pred s) := by
      unfold rowK; rw [if_neg hs]
      rw [show Nat.mul p.RS (Nat.pred s) = Nat.mul (Nat.pred s) p.RS from Nat.mul_comm _ _]
      exact shr_mod_eq_dgT p hp K (Nat.pred s)
    rw [e] at hge ⊢
    have hXLpos : 0 < p.XL := by rw [hp.hXL]; positivity
    rcases hK (Nat.pred s) with h0 | ⟨h1, h2⟩
    · rw [h0] at hge; omega
    · refine ⟨⟨?_, h1, h2⟩, fun x hx hcell => hcell (Nat.pred s) h1⟩
      exact dg_lt (X_pos p hp) K _

/-! ### 3. what the Farkas check `fkQ` gives besides the inequality -/

/-- for `c = 1` the target row is a lane-bounded packed row -/
lemma fkQ_row (p : Par) (T G F : ℕ) (hc : Nat.mod F 4 = 1) (h : fkQ p T G F = true) :
    G < p.XL ∧ rowOKQ p G = true := by
  unfold fkQ at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq, Nat.blt_eq, Nat.ble_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨_, _⟩, hG1⟩, hGm⟩, _⟩, _⟩, _⟩, _⟩ := h
  rw [if_pos hc] at hG1 hGm
  refine ⟨hG1, ?_⟩
  have hm : Nat.mod G p.XL = G := Nat.mod_eq_of_lt hG1
  unfold rowOKQ
  rw [hm, Nat.beq_eq]
  exact hGm

lemma fkQ_c2_indep (p : Par) (T G G2 F : ℕ) (hc : Nat.mod F 4 = 2) :
    fkQ p T G F = fkQ p T G2 F := by
  unfold fkQ
  have hn : ¬ (Nat.mod F 4 = 1) := by omega
  simp [hn]

/-- `c = 2`: the certificate proves `-1 >= 0` on the cell, so the cell has no point of the box -/
theorem fkQ_empty (p : Par) (hp : PF p) (T F : ℕ) (hT : ValidT p T) (hc : Nat.mod F 4 = 2)
    (h : fkQ p T 0 F = true) : ∀ x, Box x → CellT p T x → False := by
  intro x hx hcell
  have h' : fkQ p T p.emp F = true := by rw [← fkQ_c2_indep p T 0 p.emp F hc]; exact h
  have := fkQ_sound p hp T p.emp F hT h' x hx hcell
  rw [eval_emp p hp] at this
  norm_num at this

/-! ### 4. the lemma step -/

lemma decRow_add_XL (p : Par) (hp : PF p) (G : ℕ) : decRow p (G + p.XL) = decRow p G := by
  unfold decRow
  apply List.map_congr_left
  intro l hl
  have hl' := List.mem_range.1 hl
  rw [hp.hXL, dg_add_pow_low _ _ _ _ (by positivity) hl']

/-- the lemma token keeps the invariant `KOK`: the pushed row is `>= 0` on the current cell `T` -/
theorem lemR_ok (p : Par) (hp : PF p) (T K Hl K' : ℕ) (hT : ValidT p T) (hK : KOK p T K)
    (h : lemR p T K Hl = some K') : KOK p T K' := by
  unfold lemR at h
  dsimp only at h
  split at h
  · rename_i hcond
    simp only [Bool.and_eq_true, Nat.beq_eq] at hcond
    obtain ⟨hc, hk⟩ := hcond
    simp only [Option.some.injEq] at h
    subst h
    generalize hGdef : Nat.mod (Nat.shiftRight Hl 32) p.XL = G at *
    generalize hFdef : Nat.shiftRight (Nat.shiftRight Hl 32) p.WL = F at *
    have hrow := fkQ_row p T G F hc hk
    have hvr : ValidRow p (G + p.XL) :=
      validRow_of_low p hp G hrow.1 (rowOK_lanes p hp G hrow.2)
    have hfact := fkQ_sound p hp T G F hT hk
    show KOK p T (cutRow p K (G + p.XL))
    refine ⟨validT_cut p hp K _ hK.1 hvr, fun x hx hcell => ?_⟩
    exact (cellT_cut p hp K (G + p.XL) hvr x).2
      ⟨hK.2 x hx hcell, by rw [decRow_add_XL p hp]; exact hfact x hx hcell⟩
  · simp at h

/-! ### 5. three rows add up to a facet -/

lemma lane_lt2 (p : Par) (hp : PF p) (f : ℕ) (hf : ValidRow p f) (l : ℕ) (hl : l < p.L) :
    ((dg (2 ^ p.W) f l : ℕ) : ℤ) < 2 * (p.beta : ℤ) := by
  have h3 : ((dg (2 ^ p.W) f l : ℕ) : ℤ) < ((2 ^ (p.BE + 1) : ℕ) : ℤ) := by exact_mod_cast hf.2.2 l hl
  push_cast at h3
  have hbe : (p.beta : ℤ) = 2 ^ p.BE := by rw [hp.hbeta]; push_cast; ring
  rw [hbe]; linarith [h3, pow_succ (2 : ℤ) p.BE]

lemma B_big (p : Par) (hp : PF p) : (8 : ℤ) * p.beta ≤ (2 : ℤ) ^ p.W := by
  have hbe : (p.beta : ℤ) = 2 ^ p.BE := by rw [hp.hbeta]; push_cast; ring
  have h1 : 2 ^ (p.BE + 3) ≤ 2 ^ p.W := Nat.pow_le_pow_right (by norm_num) (by have := hp.hBE; omega)
  have h2 : ((2 ^ (p.BE + 3) : ℕ) : ℤ) ≤ ((2 ^ p.W : ℕ) : ℤ) := by exact_mod_cast h1
  push_cast at h2
  rw [hbe]
  calc (8 : ℤ) * 2 ^ p.BE = 2 ^ (p.BE + 3) := by ring
    _ ≤ 2 ^ p.W := h2

/-- lane error of `a + b + c = f + 2 z` (`z` = the zero row), lanes `0 .. L` -/
def E3 (p : Par) (a b c f : ℕ) (l : ℕ) : ℤ :=
  ((dg (2 ^ p.W) a l : ℕ) : ℤ) + (dg (2 ^ p.W) b l : ℕ) + (dg (2 ^ p.W) c l : ℕ) - (dg (2 ^ p.W) f l : ℕ)
    - (dg (2 ^ p.W) (p.bones + p.XL) l : ℕ) - (dg (2 ^ p.W) (p.bones + p.XL) l : ℕ)

set_option maxHeartbeats 1000000 in
lemma sum3_lanes (p : Par) (hp : PF p) (a b c f : ℕ) (ha : ValidRow p a) (hb : ValidRow p b)
    (hc : ValidRow p c) (hf : ValidRow p f) (hs : a + b + c = f + 2 * (p.bones + p.XL)) :
    ∀ l < p.L, dg (2 ^ p.W) a l + dg (2 ^ p.W) b l + dg (2 ^ p.W) c l = dg (2 ^ p.W) f l + 2 * p.beta := by
  have hB1 := base_gt_one p.W (by have := hp.hW; omega)
  have hz := validRow_zero p hp
  have hBzpos : (0 : ℤ) < (2 : ℤ) ^ p.W := by positivity
  have cast_sum : ∀ y, ValidRow p y →
      (y : ℤ) = ∑ l ∈ Finset.range (p.L + 1), ((dg (2 ^ p.W) y l : ℕ) : ℤ) * ((2 : ℤ) ^ p.W) ^ l := by
    intro y hy
    have hlt : y < (2 ^ p.W) ^ (p.L + 1) := by rw [← hp.hX]; exact hy.1
    have := congrArg (Nat.cast : ℕ → ℤ) (sum_dg hB1 (p.L + 1) y hlt)
    rw [Nat.cast_sum] at this
    simpa using this
  have hsZ : (a : ℤ) + b + c = f + ((p.bones + p.XL : ℕ) : ℤ) + ((p.bones + p.XL : ℕ) : ℤ) := by
    have := congrArg (Nat.cast : ℕ → ℤ) hs
    push_cast at this ⊢
    linarith
  have hsum0 : ∑ l ∈ Finset.range (p.L + 1), E3 p a b c f l * ((2 : ℤ) ^ p.W) ^ l = 0 := by
    have e : ∀ l, E3 p a b c f l * ((2 : ℤ) ^ p.W) ^ l =
        ((dg (2 ^ p.W) a l : ℕ) : ℤ) * ((2 : ℤ) ^ p.W) ^ l + ((dg (2 ^ p.W) b l : ℕ) : ℤ) * ((2 : ℤ) ^ p.W) ^ l
          + ((dg (2 ^ p.W) c l : ℕ) : ℤ) * ((2 : ℤ) ^ p.W) ^ l - ((dg (2 ^ p.W) f l : ℕ) : ℤ) * ((2 : ℤ) ^ p.W) ^ l
          - ((dg (2 ^ p.W) (p.bones + p.XL) l : ℕ) : ℤ) * ((2 : ℤ) ^ p.W) ^ l
          - ((dg (2 ^ p.W) (p.bones + p.XL) l : ℕ) : ℤ) * ((2 : ℤ) ^ p.W) ^ l := by
      intro l; unfold E3; ring
    simp only [e, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [← cast_sum a ha, ← cast_sum b hb, ← cast_sum c hc, ← cast_sum f hf, ← cast_sum _ hz]
    linarith
  have hbound : ∀ l < p.L + 1, |E3 p a b c f l| < (2 : ℤ) ^ p.W := by
    intro l hl
    by_cases hlL : l < p.L
    · have h1 := lane_lt2 p hp a ha l hlL
      have h2 := lane_lt2 p hp b hb l hlL
      have h3 := lane_lt2 p hp c hc l hlL
      have h4 := lane_lt2 p hp f hf l hlL
      have h5 : ((dg (2 ^ p.W) (p.bones + p.XL) l : ℕ) : ℤ) = p.beta := by rw [dg_zero_row p hp l hlL]
      have hn : ∀ y, (0 : ℤ) ≤ ((dg (2 ^ p.W) y l : ℕ) : ℤ) := fun y => Nat.cast_nonneg _
      have hbig := B_big p hp
      have hbpos : (0 : ℤ) < p.beta := by rw [hp.hbeta]; push_cast; positivity
      unfold E3
      rw [h5, abs_lt]
      constructor <;> linarith [hn a, hn b, hn c, hn f]
    · have hlL' : l = p.L := by omega
      have h0 : E3 p a b c f p.L = 0 := by
        unfold E3
        rw [ha.2.1, hb.2.1, hc.2.1, hf.2.1, hz.2.1]
        norm_num
      rw [hlL', h0, abs_zero]
      exact hBzpos
  have hall := bal_uniq ((2 : ℤ) ^ p.W) hBzpos (p.L + 1) (E3 p a b c f) hbound hsum0
  intro l hl
  have h0 := hall l (by omega)
  unfold E3 at h0
  rw [dg_zero_row p hp l hl] at h0
  have : ((dg (2 ^ p.W) a l + dg (2 ^ p.W) b l + dg (2 ^ p.W) c l : ℕ) : ℤ)
      = ((dg (2 ^ p.W) f l + 2 * p.beta : ℕ) : ℤ) := by
    push_cast; linarith
  exact_mod_cast this

lemma evalRow_add3 (nv : ℕ) (r a b c : List ℤ)
    (h : ∀ t < nv + 1, cf r t = cf a t + cf b t + cf c t) (x : ℕ → ℝ) :
    evalRow nv r x = evalRow nv a x + evalRow nv b x + evalRow nv c x := by
  unfold evalRow lin
  rw [h 0 (by omega)]
  have e : ∀ v ∈ Finset.range nv, (cf r (v + 1) : ℝ) * x v
      = (cf a (v + 1) : ℝ) * x v + (cf b (v + 1) : ℝ) * x v + (cf c (v + 1) : ℝ) * x v := by
    intro v hv
    rw [h (v + 1) (by have := Finset.mem_range.1 hv; omega)]
    push_cast; ring
  rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, Finset.sum_add_distrib]
  push_cast; ring

end Delta5.N7acc.Q

#print axioms Delta5.N7acc.Q.rowK_ok
#print axioms Delta5.N7acc.Q.lemR_ok
#print axioms Delta5.N7acc.Q.sum3_lanes
#print axioms Delta5.N7acc.Q.fkQ_empty
