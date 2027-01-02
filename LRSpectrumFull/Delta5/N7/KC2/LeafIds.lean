import Mathlib
import LRSpectrumFull.Delta5.N7.KC2.Run

/-!
# N7.KC2.LeafIds: first pieces of STEP 3 (leaf soundness), KC2_IMPL 2027-01-02

Proved here: table-digit reads of KC2 are `dgT`, a valid row is `>= XL` and below `XL + XL/3`, a digit of a valid lemma stack is `0` or a valid row that
is `>= 0` on the cell, and the two identity shapes of the KC2 leaf (`r + D1 = D2 + Z` and `r1 + r2 + r3 = V + 2 Z`), WITHOUT the production test `XL <= r`
(dropped by KC2): `r` is forced to be a genuine row by a size argument.
-/

namespace KC2
open Delta5.N7acc Delta5.N7acc.Q Delta5.N7acc.M1

lemma dig_eq (kp : KC2.Par) (p : Q.Par) (hp : PF p) (hc : Compat kp p) (t i : ℕ) :
    Nat.mod (Nat.shiftRight t (Nat.mul kp.RS i)) kp.X = dgT p t i := by
  rw [hc.hRS, hc.hX, show Nat.mul p.RS i = Nat.mul i p.RS from Nat.mul_comm _ _]
  exact shr_mod_eq_dgT p hp t i

lemma digK_eq (kp : KC2.Par) (p : Q.Par) (hp : PF p) (hc : Compat kp p) (t i : ℕ) :
    Nat.shiftRight (Nat.land t (Nat.shiftLeft kp.Xm1 (Nat.mul kp.RS i))) (Nat.mul kp.RS i) = dgT p t i := by
  rw [hc.hXm1, digit_eq p hp, ← hc.hX]
  exact dig_eq kp p hp hc t i

/-- a valid row is in `[XL, XL + XL/3)` -/
lemma validRow_bounds (p : Q.Par) (hp : PF p) (f : ℕ) (h : ValidRow p f) : p.XL ≤ f ∧ 3 * (f - p.XL) < p.XL := by
  obtain ⟨hlt, hL, hlan⟩ := h
  have hB1 := base_gt_one p.W (by have := hp.hW; omega)
  have hXLpos : 0 < p.XL := by rw [hp.hXL]; positivity
  have hXE : p.X = p.XL * 2 ^ p.W := X_eq p hp
  have hd : f / p.XL = 1 := by
    have h1 : dg (2 ^ p.W) f p.L = f / p.XL % 2 ^ p.W := by
      unfold dg; rw [hp.hXL]
    rw [h1] at hL
    have h2 : f / p.XL < 2 ^ p.W := by
      rw [Nat.div_lt_iff_lt_mul hXLpos]; rw [hXE] at hlt; linarith
    rwa [Nat.mod_eq_of_lt h2] at hL
  have hf : f = p.XL + f % p.XL := by
    have := Nat.div_add_mod f p.XL
    rw [hd] at this; omega
  have hmod : f % p.XL < p.XL := Nat.mod_lt _ hXLpos
  have hsum := sum_dg hB1 p.L (f % p.XL) (by rw [← hp.hXL]; exact hmod)
  have hlan' : ∀ l < p.L, dg (2 ^ p.W) (f % p.XL) l < 2 ^ (p.BE + 1) := by
    intro l hl
    have e : dg (2 ^ p.W) (f % p.XL) l = dg (2 ^ p.W) f l := by
      rw [hp.hXL]; exact dg_mod_pow _ _ _ _ (by positivity) hl
    rw [e]; exact hlan l hl
  have h3 : ∀ l < p.L, 3 * dg (2 ^ p.W) (f % p.XL) l < 2 ^ p.W := by
    intro l hl
    have := hlan' l hl
    have hb : 2 ^ (p.BE + 1) * 4 ≤ 2 ^ p.W := by
      have : 2 ^ (p.BE + 3) ≤ 2 ^ p.W := Nat.pow_le_pow_right (by norm_num) (by have := hp.hBE; omega)
      calc 2 ^ (p.BE + 1) * 4 = 2 ^ (p.BE + 3) := by ring
        _ ≤ _ := this
    omega
  have hk := kron_lt hB1 p.L (fun l => 3 * dg (2 ^ p.W) (f % p.XL) l) h3
  have : 3 * (f % p.XL) = ∑ l ∈ Finset.range p.L, (3 * dg (2 ^ p.W) (f % p.XL) l) * (2 ^ p.W) ^ l := by
    conv_lhs => rw [hsum]
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro l _; ring
  have hk' : 3 * (f % p.XL) < p.XL := by
    rw [this]; exact lt_of_lt_of_eq hk hp.hXL.symm
  exact ⟨by omega, by omega⟩

/-- digit of a valid lemma stack -/
lemma kdigit_cases (p : Q.Par) (hp : PF p) (T K' : ℕ) (hK : KOK p T K') (s : ℕ) :
    dgT p K' s = 0 ∨ (ValidRow p (dgT p K' s) ∧
      ∀ x, Box x → CellT p T x → 0 ≤ evalRow (p.L - 1) (decRow p (dgT p K' s)) x) := by
  rcases hK.1 s with h0 | ⟨h1, h2⟩
  · exact Or.inl h0
  · exact Or.inr ⟨⟨dg_lt (X_pos p hp) K' s, h1, h2⟩, fun x hx hc => hK.2 x hx hc s h1⟩

/-- the pair identity `r + D1 = D2 + Z` with `r` a digit of the lemma stack -/
theorem id2_sound (p : Q.Par) (hp : PF p) (T K' s D1 D2 : ℕ) (hK : KOK p T K') (v1 : ValidRow p D1) (v2 : ValidRow p D2)
    (h : dgT p K' s + D1 = D2 + (p.bones + p.XL)) :
    ∀ x, Box x → CellT p T x → evalRow (p.L - 1) (decRow p D1) x ≤ evalRow (p.L - 1) (decRow p D2) x := by
  have hb1 := validRow_bounds p hp _ v1
  have hb2 := validRow_bounds p hp _ v2
  have hz := validRow_zero p hp
  have hbz := validRow_bounds p hp _ hz
  rcases kdigit_cases p hp T K' hK s with h0 | ⟨hv, hnn⟩
  · rw [h0] at h; omega
  · have hb := validRow_bounds p hp _ hv
    have hidl := sum3_lanes p hp (dgT p K' s) D1 (p.bones + p.XL) D2 hv v1 hz v2 (by omega)
    intro x hx hc
    have hL1 := hp.hL1
    have hev : evalRow (p.L - 1) (decRow p D2) x =
        evalRow (p.L - 1) (decRow p (dgT p K' s)) x + evalRow (p.L - 1) (decRow p D1) x + evalRow (p.L - 1) [] x := by
      apply evalRow_add3
      intro t ht
      have htl : t < p.L := by omega
      rw [cf_decRow p _ t htl, cf_decRow p _ t htl, cf_decRow p _ t htl, cf_nil]
      have h' := hidl t htl
      rw [dg_zero_row p hp t htl] at h'
      have h'' : ((dg (2 ^ p.W) (dgT p K' s) t + dg (2 ^ p.W) D1 t + p.beta : ℕ) : ℤ)
          = ((dg (2 ^ p.W) D2 t + 2 * p.beta : ℕ) : ℤ) := by exact_mod_cast h'
      push_cast at h''
      linarith
    rw [hev, evalRow_nil]
    have := hnn x hx hc
    linarith

/-- the validity identity `r1 + r2 + r3 = V + 2 Z` with `r_i` digits of the lemma stack -/
theorem id3_sound (p : Q.Par) (hp : PF p) (T K' s1 s2 s3 V : ℕ) (hK : KOK p T K') (hV : ValidRow p V)
    (h : dgT p K' s1 + dgT p K' s2 + dgT p K' s3 = V + 2 * (p.bones + p.XL)) :
    ∀ x, Box x → CellT p T x → 0 ≤ evalRow (p.L - 1) (decRow p V) x := by
  have hbV := validRow_bounds p hp _ hV
  have hz := validRow_zero p hp
  have hbz := validRow_bounds p hp _ hz
  have hc1 := kdigit_cases p hp T K' hK s1
  have hc2 := kdigit_cases p hp T K' hK s2
  have hc3 := kdigit_cases p hp T K' hK s3
  have hb : ∀ s, dgT p K' s = 0 ∨ (p.XL ≤ dgT p K' s ∧ 3 * (dgT p K' s - p.XL) < p.XL) := by
    intro s
    rcases kdigit_cases p hp T K' hK s with h0 | ⟨hv, _⟩
    · exact Or.inl h0
    · exact Or.inr (validRow_bounds p hp _ hv)
  have hv1 : ValidRow p (dgT p K' s1) := by
    rcases hc1 with h0 | ⟨hv, _⟩
    · rcases hb s2 with h2 | h2 <;> rcases hb s3 with h3 | h3 <;> (rw [h0] at h; omega)
    · exact hv
  have hv2 : ValidRow p (dgT p K' s2) := by
    rcases hc2 with h0 | ⟨hv, _⟩
    · rcases hb s1 with h2 | h2 <;> rcases hb s3 with h3 | h3 <;> (rw [h0] at h; omega)
    · exact hv
  have hv3 : ValidRow p (dgT p K' s3) := by
    rcases hc3 with h0 | ⟨hv, _⟩
    · rcases hb s1 with h2 | h2 <;> rcases hb s2 with h3 | h3 <;> (rw [h0] at h; omega)
    · exact hv
  have hlan := sum3_lanes p hp _ _ _ V hv1 hv2 hv3 hV (by omega)
  intro x hx hc
  have hL1 := hp.hL1
  have hev : evalRow (p.L - 1) (decRow p V) x =
      evalRow (p.L - 1) (decRow p (dgT p K' s1)) x + evalRow (p.L - 1) (decRow p (dgT p K' s2)) x
        + evalRow (p.L - 1) (decRow p (dgT p K' s3)) x := by
    apply evalRow_add3
    intro t ht
    have htl : t < p.L := by omega
    rw [cf_decRow p _ t htl, cf_decRow p _ t htl, cf_decRow p _ t htl, cf_decRow p _ t htl]
    have h' : ((dg (2 ^ p.W) (dgT p K' s1) t + dg (2 ^ p.W) (dgT p K' s2) t + dg (2 ^ p.W) (dgT p K' s3) t : ℕ) : ℤ)
        = ((dg (2 ^ p.W) V t + 2 * p.beta : ℕ) : ℤ) := by exact_mod_cast hlan t htl
    push_cast at h'
    linarith
  rw [hev]
  have a1 := (kdigit_cases p hp T K' hK s1).resolve_left (by rintro h0; exact absurd h0 (by have := (validRow_bounds p hp _ hv1).1; omega))
  have a2 := (kdigit_cases p hp T K' hK s2).resolve_left (by rintro h0; exact absurd h0 (by have := (validRow_bounds p hp _ hv2).1; omega))
  have a3 := (kdigit_cases p hp T K' hK s3).resolve_left (by rintro h0; exact absurd h0 (by have := (validRow_bounds p hp _ hv3).1; omega))
  have := a1.2 x hx hc
  have := a2.2 x hx hc
  have := a3.2 x hx hc
  linarith

end KC2

#print axioms KC2.validRow_bounds
#print axioms KC2.id2_sound
#print axioms KC2.id3_sound
