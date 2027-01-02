import Mathlib
import LRSpectrumFull.Delta5.N7.KC2.ParFacts

/-!
# N7.KC2.Rows1: the row arithmetic of the KC2 leaf (LEAF-B items 1 and 3, KC2_IMPL round 2, 2027-01-02)

`Compat2 kp p H` ties the header-dependent KC2 constants to the header.  `LtE` / `UpE` are the two digit formulas of `loopRows`, copied literally.
`LtE_eq`: `LtE = lowQ + XL`; `UpE_eq`: `UpE = rowNatQ (upF ..)`; the head digits; the token guard `QLIM` against `tokOK`.
-/

namespace KC2
open Delta5.N7acc Delta5.N7acc.Q Delta5.N7acc.M1

/-- the header-dependent constants of `KC2.Par` -/
structure Compat2 (kp : KC2.Par) (p : Q.Par) (H : Hdr) : Prop where
  hsc : kp.sc = H.sc.toNat
  hscz : (H.sc : ℤ) = (kp.sc : ℤ)
  hscm2 : kp.scm2 = kp.sc - 2
  hc2sc1 : kp.c2sc1 = 2 * kp.sc + 1
  hbp1 : kp.bp1 = p.beta + 1
  hQLIM : kp.QLIM = (p.beta - 1) / 4
  hn : kp.n = H.n
  hn1 : kp.n1 = H.n - 1
  hNW : kp.NW = H.wins.length

/-- window decoding -/
def WinOK (kp : KC2.Par) (H : Hdr) : Prop :=
  ∀ w < kp.NW, ∃ j a b : ℤ, H.wins[w]? = some (j, a, b) ∧ 0 < j ∧ fld kp.WJ w = j.toNat ∧
    (fld kp.WA w : ℤ) = a + 64 ∧ (fld kp.WB w : ℤ) = b + 64

def LtE (kp : KC2.Par) (jj t u : ℕ) : ℕ :=
  Nat.add (Nat.sub (Nat.sub kp.Z (Nat.shiftLeft kp.beta (Nat.mul kp.W (Nat.succ t)))) (Nat.shiftLeft jj (Nat.mul kp.W (Nat.add kp.n t))))
    (Nat.shiftLeft (Nat.sub (Nat.add kp.bp1 (Nat.mul kp.sc (Nat.shiftRight (Nat.succ u) 1)))
        (Nat.mul (Nat.mul 2 (Nat.mod u 2)) (Nat.mul kp.sc (Nat.shiftRight (Nat.succ u) 1)))) (Nat.mul kp.W (Nat.succ t)))

def UpE (kp : KC2.Par) (jf Lt t : ℕ) : ℕ :=
  Nat.sub (Nat.add Lt (Nat.shiftLeft kp.scm2 (Nat.mul kp.W (Nat.succ t)))) jf

lemma shl_unit (p : Q.Par) (x s : ℕ) : Nat.shiftLeft x (Nat.mul p.W s) = x * unitQ p s := by
  unfold unitQ; exact Nat.shiftLeft_eq x _

lemma shl_unitz (p : Q.Par) (x s : ℕ) : ((Nat.shiftLeft x (Nat.mul p.W s) : ℕ) : ℤ) = (x : ℤ) * (ZZ p) ^ s := by
  rw [shl_unit, Nat.cast_mul, unitQ_cast]

lemma lane_sum_le (p : Q.Par) (hp : PF p) (a b : ℕ) (hab : a ≠ b) (ha : a < p.L) (hb : b < p.L) :
    (p.beta : ℤ) * ((ZZ p) ^ a + (ZZ p) ^ b) ≤ (p.bones : ℤ) := by
  rw [bones_cast p hp]
  have h : ∑ l ∈ ({a, b} : Finset ℕ), (p.beta : ℤ) * (ZZ p) ^ l ≤ ∑ l ∈ Finset.range p.L, (p.beta : ℤ) * (ZZ p) ^ l := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> simp [Finset.mem_range, *]
    · intro i _ _
      unfold ZZ; positivity
  rw [Finset.sum_pair hab] at h
  linarith

lemma zpow_nn (p : Q.Par) (l : ℕ) : (0 : ℤ) ≤ (ZZ p) ^ l := by unfold ZZ; positivity

lemma cc_cast (sN u beta : ℕ) (hb : sN * ((u + 1) / 2) ≤ beta + 1) :
    ((Nat.sub (Nat.add (beta + 1) (Nat.mul sN (Nat.shiftRight (Nat.succ u) 1)))
      (Nat.mul (Nat.mul 2 (Nat.mod u 2)) (Nat.mul sN (Nat.shiftRight (Nat.succ u) 1))) : ℕ) : ℤ)
      = (beta : ℤ) + 1 + (sN : ℤ) * zz u := by
  rw [shr_eq]
  simp only [Nat.succ_eq_add_one, pow_one, Nat.mul_eq, Nat.add_eq, Nat.sub_eq]
  have e : Nat.mod u 2 = u % 2 := rfl
  rw [e]
  rcases Nat.mod_two_eq_zero_or_one u with h | h
  · have hzz : zz u = ((u / 2 : ℕ) : ℤ) := by rw [zz_eq, if_pos h]
    have ha : (u + 1) / 2 = u / 2 := by omega
    rw [h, ha, hzz]
    simp only [mul_zero, zero_mul, Nat.sub_zero]
    push_cast; ring
  · have hzz : zz u = -(((u + 1) / 2 : ℕ) : ℤ) := by rw [zz_eq, if_neg (by omega)]
    rw [h, hzz]
    have hle : 2 * 1 * (sN * ((u + 1) / 2)) ≤ beta + 1 + sN * ((u + 1) / 2) := by omega
    rw [Nat.cast_sub hle]
    push_cast; ring

lemma packQ_pr_cast (p : Q.Par) (hp : PF p) (nv : ℕ) (hL : p.L = nv + 1) (a b c : List ℤ)
    (ha : RowFit p a) (hb : RowFit p b) (hc : RowFit p c) (hr : RowFit p (pr nv a b c)) :
    ((packQ p (pr nv a b c) : ℕ) : ℤ) = (packQ p b : ℤ) + (p.b2ones : ℤ) - (packQ p a : ℤ) - (packQ p c : ℤ) := by
  have ca := packQ_cast p hp a ha
  have cb := packQ_cast p hp b hb
  have cc := packQ_cast p hp c hc
  have cr := packQ_cast p hp _ hr
  have hb2 := b2ones_cast p hp
  have hterm : ∀ l ∈ Finset.range p.L,
      ((cf b l + (p.beta : ℤ)) * ((2 : ℤ) ^ p.W) ^ l + (2 * (p.beta : ℤ)) * ((2 : ℤ) ^ p.W) ^ l)
        - (cf a l + (p.beta : ℤ)) * ((2 : ℤ) ^ p.W) ^ l - (cf c l + (p.beta : ℤ)) * ((2 : ℤ) ^ p.W) ^ l
      = (cf (pr nv a b c) l + (p.beta : ℤ)) * ((2 : ℤ) ^ p.W) ^ l := by
    intro l hl
    have hl' : l < nv + 1 := by have := Finset.mem_range.1 hl; omega
    have e : cf (pr nv a b c) l = cf b l - cf a l - cf c l := by unfold pr; exact cf_mk _ _ _ hl'
    rw [e]; ring
  rw [cb, ca, cc, cr, hb2]
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  exact (Finset.sum_congr rfl hterm).symm

lemma b2ones_two (p : Q.Par) (hp : PF p) : p.b2ones = 2 * p.bones := by
  rw [hp.hb2ones, hp.hbones]; ring

lemma zrow_small (p : Q.Par) (hp : PF p) (nv : ℕ) (hL : p.L = nv + 1) :
    RowFit p (zrow nv) ∧ ∀ l < p.L, 4 * |cf (zrow nv) l| < (p.beta : ℤ) := by
  have hb0 : (0 : ℤ) < p.beta := by rw [hp.hbeta]; push_cast; positivity
  refine ⟨⟨?_, fun l hl => ?_⟩, fun l hl => ?_⟩
  · unfold zrow mk; simp [hL]
  · have : l < nv + 1 := by omega
    unfold zrow; rw [cf_mk _ _ _ this]; simpa using hb0
  · have : l < nv + 1 := by omega
    unfold zrow; rw [cf_mk _ _ _ this]; simpa using hb0

/-- `U - jf = rowNatQ (up - jf)` for a packed up-row -/
lemma sub_jf_digit (p : Q.Par) (hp : PF p) (nv : ℕ) (hL : p.L = nv + 1) (b jfrow : List ℤ)
    (hb : RowFit p b ∧ ∀ l < p.L, 4 * |cf b l| < (p.beta : ℤ))
    (hj : RowFit p jfrow ∧ ∀ l < p.L, 4 * |cf jfrow l| < (p.beta : ℤ)) (jf U : ℕ)
    (hjf : (jf : ℤ) = lzR p jfrow) (hU : (U : ℤ) = (packQ p b : ℤ) + (p.XL : ℤ)) :
    Nat.sub U jf = rowNatQ p (upF nv b jfrow) := by
  obtain ⟨hz1, hz2⟩ := zrow_small p hp nv hL
  have hfit := rowFit_pr_of_small p nv hL (zrow nv) b jfrow hz2 hb.2 hj.2
  have hc := packQ_pr_cast p hp nv hL (zrow nv) b jfrow hz1 hb.1 hj.1 hfit
  rw [← packQ_zrow p hp nv hL, b2ones_two p hp] at hc
  have hpj := packQ_lz p hp jfrow hj.1
  rw [rowNatQ_eq]
  unfold upF
  apply sub_of_cast
  push_cast at hc ⊢
  rw [hU]
  linarith

lemma tokOK_of_guard (kp : KC2.Par) (p : Q.Par) (hc : Compat kp p) (hQ : kp.QLIM = (p.beta - 1) / 4)
    (sN jN u c0 : ℕ) (hc0 : c0 = 2 * sN + 1 + sN * jN)
    (h : Nat.sub (Nat.add (Nat.mul sN u) c0) kp.QLIM = 0) : tokOK p sN jN u = true := by
  unfold tokOK
  simp only [Nat.blt_eq, Nat.mul_eq, Nat.add_eq, Nat.succ_eq_add_one, Nat.sub_eq] at h ⊢
  rw [hQ] at h
  have e : sN * (u + 1) = sN * u + sN := by ring
  rw [e]
  subst hc0
  omega

lemma tokOK_small (p : Q.Par) (sN jN u : ℕ) (h : tokOK p sN jN u = true) :
    sN * ((u + 1) / 2) ≤ p.beta + 1 ∧ sN * jN < p.beta := by
  unfold tokOK at h
  simp only [Nat.blt_eq, Nat.mul_eq, Nat.add_eq, Nat.succ_eq_add_one] at h
  have h1 : sN * ((u + 1) / 2) ≤ sN * (u + 1) := Nat.mul_le_mul_left _ (by omega)
  constructor <;> nlinarith

end KC2
