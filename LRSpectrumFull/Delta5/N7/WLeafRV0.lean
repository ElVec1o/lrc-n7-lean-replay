import Mathlib
import LRSpectrumFull.Delta5.N7.WLeafRS3

/-!
# N7.WLeafRV0: integer-value calculus for packed rows (RDSOUND_R5, 2026-12-31)

`lzR p r = sum_l cf r l * Z^l` (Z = 2^W).  A natural number `x` is `packQ p r` as soon as `RowFit p r` and
`(x : Z) = lzR p r + bones`.  Sparse rows (`ent`) have `lzR = sum c_i Z^{t_i}`; unit powers, `addI`, truncated subtraction.
-/

namespace Delta5.N7acc.Q
open Delta5.N7acc

def ZZ (p : Par) : ℤ := (2 : ℤ) ^ p.W

def lzR (p : Par) (r : List ℤ) : ℤ := ∑ l ∈ Finset.range p.L, cf r l * (ZZ p) ^ l

lemma unitQ_cast (p : Par) (t : ℕ) : ((unitQ p t : ℕ) : ℤ) = (ZZ p) ^ t := by
  unfold unitQ ZZ
  rw [Nat.pow_eq, Nat.mul_eq]
  push_cast
  rw [pow_mul]

lemma bones_cast (p : Par) (hp : PF p) : ((p.bones : ℕ) : ℤ) = ∑ l ∈ Finset.range p.L, (p.beta : ℤ) * (ZZ p) ^ l := by
  rw [hp.hbones, hp.hones]; unfold onesN ZZ
  push_cast
  rw [Finset.mul_sum]

lemma packQ_lz (p : Par) (hp : PF p) (r : List ℤ) (hr : RowFit p r) :
    ((packQ p r : ℕ) : ℤ) = lzR p r + (p.bones : ℤ) := by
  rw [packQ_cast p hp r hr, bones_cast p hp]
  unfold lzR
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro l _
  simp only [ZZ]
  ring

lemma pack_eq (p : Par) (hp : PF p) (r : List ℤ) (hr : RowFit p r) (x : ℕ)
    (h : (x : ℤ) = lzR p r + (p.bones : ℤ)) : x = packQ p r := by
  have := packQ_lz p hp r hr
  exact_mod_cast h.trans this.symm

lemma sub_of_cast {x y P : ℕ} (h : (x : ℤ) - (y : ℤ) = (P : ℤ)) : Nat.sub x y = P := by
  simp only [Nat.sub_eq]; omega

lemma addI_cast (acc : ℕ) (c : ℤ) (u : ℕ) (h : 0 ≤ (acc : ℤ) + c * (u : ℤ)) :
    ((addI acc c u : ℕ) : ℤ) = (acc : ℤ) + c * (u : ℤ) := by
  unfold addI
  cases c with
  | ofNat a => simp only [Nat.add_eq, Nat.mul_eq, Int.ofNat_eq_natCast]; push_cast; ring
  | negSucc a =>
    simp only [Nat.sub_eq, Nat.mul_eq, Nat.succ_eq_add_one] at h ⊢
    rw [Int.negSucc_eq] at h ⊢
    push_cast at h ⊢
    have h2 : (a + 1) * u ≤ acc := by
      have : (((a + 1) * u : ℕ) : ℤ) ≤ (acc : ℤ) := by push_cast; nlinarith
      exact_mod_cast this
    rw [Nat.cast_sub h2]; push_cast; ring

/-! ### sparse rows -/

def Sf (es : List (ℕ × ℤ)) (l : ℕ) : ℤ := (es.map fun e => if e.1 = l then e.2 else 0).sum

lemma cf_ent (nv : ℕ) (es : List (ℕ × ℤ)) (l : ℕ) (hl : l < nv + 1) : cf (ent nv es) l = Sf es l := by
  unfold ent Sf
  exact cf_mk _ _ _ hl

lemma Sf_cons (e : ℕ × ℤ) (es : List (ℕ × ℤ)) (l : ℕ) :
    Sf (e :: es) l = (if e.1 = l then e.2 else 0) + Sf es l := by
  simp [Sf]

lemma Sf_nil (l : ℕ) : Sf [] l = 0 := by simp [Sf]

lemma abs_Sf_le (es : List (ℕ × ℤ)) (l : ℕ) : |Sf es l| ≤ (es.map fun e => |e.2|).sum := by
  induction es with
  | nil => simp [Sf_nil]
  | cons e es ih =>
    rw [Sf_cons]
    simp only [List.map_cons, List.sum_cons]
    calc |(if e.1 = l then e.2 else 0) + Sf es l| ≤ |(if e.1 = l then e.2 else 0)| + |Sf es l| := abs_add_le _ _
      _ ≤ |e.2| + (es.map fun e => |e.2|).sum := by
        apply add_le_add _ ih
        split_ifs <;> simp
      _ = _ := rfl

lemma sum_Sf (p : Par) (es : List (ℕ × ℤ)) (h : ∀ e ∈ es, e.1 < p.L) :
    ∑ l ∈ Finset.range p.L, Sf es l * (ZZ p) ^ l = (es.map fun e => e.2 * (ZZ p) ^ e.1).sum := by
  induction es with
  | nil => simp [Sf_nil]
  | cons e es ih =>
    have h1 : e.1 < p.L := h e (by simp)
    have h2 : ∀ e' ∈ es, e'.1 < p.L := fun e' he' => h e' (by simp [he'])
    simp only [Sf_cons, add_mul, Finset.sum_add_distrib]
    rw [ih h2]
    simp only [List.map_cons, List.sum_cons]
    congr 1
    simp only [ite_mul, zero_mul]
    rw [Finset.sum_ite_eq]
    simp [Finset.mem_range, h1]

lemma ent_fit (p : Par) (nv : ℕ) (hL : p.L = nv + 1) (es : List (ℕ × ℤ))
    (h : 4 * (es.map fun e => |e.2|).sum < (p.beta : ℤ)) :
    RowFit p (ent nv es) ∧ ∀ l < p.L, 4 * |cf (ent nv es) l| < (p.beta : ℤ) := by
  have hs : ∀ l < p.L, 4 * |cf (ent nv es) l| < (p.beta : ℤ) := by
    intro l hl
    rw [cf_ent nv es l (by omega)]
    have := abs_Sf_le es l
    linarith
  have hnn : 0 ≤ (es.map fun e => |e.2|).sum := List.sum_nonneg (by
    intro x hx; simp only [List.mem_map] at hx; obtain ⟨e, _, rfl⟩ := hx; exact abs_nonneg _)
  refine ⟨⟨by unfold ent; rw [length_mk]; omega, fun l hl => ?_⟩, hs⟩
  have := hs l hl
  have h0 := abs_nonneg (cf (ent nv es) l)
  linarith

lemma ent_lz (p : Par) (nv : ℕ) (hL : p.L = nv + 1) (es : List (ℕ × ℤ)) (h : ∀ e ∈ es, e.1 < p.L) :
    lzR p (ent nv es) = (es.map fun e => e.2 * (ZZ p) ^ e.1).sum := by
  unfold lzR
  rw [← sum_Sf p es h]
  apply Finset.sum_congr rfl
  intro l hl
  rw [cf_ent nv es l (by have := Finset.mem_range.1 hl; omega)]

/-- packed value of a sparse row -/
lemma ent_pack (p : Par) (hp : PF p) (nv : ℕ) (hL : p.L = nv + 1) (es : List (ℕ × ℤ)) (h : ∀ e ∈ es, e.1 < p.L)
    (hf : 4 * (es.map fun e => |e.2|).sum < (p.beta : ℤ)) (x : ℕ)
    (hx : (x : ℤ) = (p.bones : ℤ) + (es.map fun e => e.2 * (ZZ p) ^ e.1).sum) : x = packQ p (ent nv es) := by
  apply pack_eq p hp _ (ent_fit p nv hL es hf).1
  rw [ent_lz p nv hL es h, hx]; ring

/-! ### `mk` rows -/

lemma lz_mk (p : Par) (nv : ℕ) (hL : p.L = nv + 1) (g : ℕ → ℤ) :
    lzR p (mk nv g) = ∑ l ∈ Finset.range p.L, g l * (ZZ p) ^ l := by
  unfold lzR
  apply Finset.sum_congr rfl
  intro l hl
  rw [cf_mk nv l g (by have := Finset.mem_range.1 hl; omega)]

lemma mk_fit (p : Par) (nv : ℕ) (hL : p.L = nv + 1) (g : ℕ → ℤ) (h : ∀ l < p.L, |g l| < (p.beta : ℤ)) :
    RowFit p (mk nv g) := by
  refine ⟨by rw [length_mk]; omega, fun l hl => ?_⟩
  rw [cf_mk nv l g (by omega)]; exact h l hl

end Delta5.N7acc.Q

#print axioms Delta5.N7acc.Q.ent_pack
#print axioms Delta5.N7acc.Q.addI_cast
