import Mathlib
import LRSpectrumFull.Delta5.N7.WLeafQ2H

/-!
# N7.WLeafQ2I: packed rows (LEAN_WLEAFQ2, 2026-12-26)

`packQ`/`rowNatQ` digits, `decRow (rowNatQ r) = r` for rows whose lanes fit, valid rows.
-/

namespace Delta5.N7acc.Q
open Delta5.N7acc

/-- a row fits: length `L`, every coefficient `|a| < 2^BE` (so the lane `a + 2^BE` is in `(0, 2^(BE+1))`) -/
def RowFit (p : Par) (r : List ℤ) : Prop := r.length = p.L ∧ ∀ l < p.L, |cf r l| < (p.beta : ℤ)

lemma shl_eq (a b : ℕ) : Nat.shiftLeft a b = a * 2 ^ b := Nat.shiftLeft_eq a b

lemma packQ_foldr (W : ℕ) (g : ℕ → ℕ) : ∀ (n init : ℕ),
    (List.range n).foldr (fun l acc => Nat.add (Nat.shiftLeft acc W) (g l)) init
      = init * (2 ^ W) ^ n + ∑ l ∈ Finset.range n, g l * (2 ^ W) ^ l := by
  intro n
  induction n with
  | zero => intro init; simp
  | succ n ih =>
    intro init
    rw [List.range_succ, List.foldr_append]
    simp only [List.foldr_cons, List.foldr_nil]
    rw [ih, Finset.sum_range_succ, shl_eq]
    simp only [Nat.add_eq]
    ring

lemma packQ_sum (p : Par) (r : List ℤ) : packQ p r =
    ∑ l ∈ Finset.range p.L, (r.getD l 0 + (p.beta : ℤ)).toNat * (2 ^ p.W) ^ l := by
  unfold packQ
  rw [packQ_foldr p.W (fun l => (r.getD l 0 + (p.beta : ℤ)).toNat) p.L 0]
  simp

lemma toNat_lt_of_fit (p : Par) (hp : PF p) (a : ℤ) (ha : |a| < (p.beta : ℤ)) : (a + (p.beta : ℤ)).toNat < 2 ^ (p.BE + 1) := by
  have hb : (p.beta : ℤ) = 2 ^ p.BE := by rw [hp.hbeta]; push_cast; ring
  have h1 := abs_lt.1 ha
  rw [hb] at h1
  have : a + (p.beta : ℤ) < 2 ^ (p.BE + 1) := by rw [hb, pow_succ]; linarith [h1.2]
  have h2 : 0 ≤ a + (p.beta : ℤ) := by rw [hb]; linarith [h1.1]
  have h3 : ((a + (p.beta : ℤ)).toNat : ℤ) = a + (p.beta : ℤ) := Int.toNat_of_nonneg h2
  have : ((a + (p.beta : ℤ)).toNat : ℤ) < ((2 ^ (p.BE + 1) : ℕ) : ℤ) := by rw [h3]; push_cast; exact this
  exact_mod_cast this

lemma pow_lt_B (p : Par) (hp : PF p) : 2 ^ (p.BE + 1) < 2 ^ p.W :=
  Nat.pow_lt_pow_right (by norm_num) (by have := hp.hBE; omega)

lemma dg_packQ (p : Par) (hp : PF p) (r : List ℤ) (hr : RowFit p r) :
    ∀ l < p.L, dg (2 ^ p.W) (packQ p r) l = (cf r l + (p.beta : ℤ)).toNat := by
  have hB1 := base_gt_one p.W (by have := hp.hW; omega)
  intro l hl
  rw [packQ_sum]
  exact dg_of_sum hB1 p.L (fun l => (r.getD l 0 + (p.beta : ℤ)).toNat)
    (fun l hl => lt_trans (toNat_lt_of_fit p hp _ (hr.2 l hl)) (pow_lt_B p hp)) l hl

lemma packQ_lt (p : Par) (hp : PF p) (r : List ℤ) (hr : RowFit p r) : packQ p r < p.XL := by
  have hB1 := base_gt_one p.W (by have := hp.hW; omega)
  rw [packQ_sum, hp.hXL]
  exact kron_lt hB1 p.L _ (fun l hl => lt_trans (toNat_lt_of_fit p hp _ (hr.2 l hl)) (pow_lt_B p hp))

lemma rowNatQ_eq (p : Par) (r : List ℤ) : rowNatQ p r = packQ p r + p.XL := rfl

/-- digits of the table row of a fitting row -/
lemma dg_rowNatQ (p : Par) (hp : PF p) (r : List ℤ) (hr : RowFit p r) :
    (∀ l < p.L, dg (2 ^ p.W) (rowNatQ p r) l = (cf r l + (p.beta : ℤ)).toNat) ∧ dg (2 ^ p.W) (rowNatQ p r) p.L = 1 := by
  have hB1 := base_gt_one p.W (by have := hp.hW; omega)
  have hlt := packQ_lt p hp r hr
  rw [rowNatQ_eq]
  constructor
  · intro l hl
    rw [← dg_packQ p hp r hr l hl]
    unfold dg
    rw [hp.hXL] at hlt ⊢
    -- (x + B^L) / B^l % B = x / B^l % B  for l < L
    have : (packQ p r + (2 ^ p.W) ^ p.L) / (2 ^ p.W) ^ l = packQ p r / (2 ^ p.W) ^ l + (2 ^ p.W) ^ (p.L - l) := by
      have hpl : (2 ^ p.W) ^ p.L = (2 ^ p.W) ^ l * (2 ^ p.W) ^ (p.L - l) := by
        rw [← pow_add]; congr 1; omega
      rw [hpl, Nat.add_mul_div_left _ _ (by positivity)]
    rw [this]
    have hL : p.L - l = (p.L - l - 1) + 1 := by omega
    rw [hL, pow_succ]
    simp [Nat.add_mul_mod_self_right]
  · unfold dg
    rw [hp.hXL] at hlt ⊢
    rw [Nat.add_div_right _ (by positivity), Nat.div_eq_of_lt hlt]
    simp [Nat.mod_eq_of_lt hB1]

lemma toNat_cast_sub (p : Par) (a : ℤ) (ha : |a| < (p.beta : ℤ)) :
    (((a + (p.beta : ℤ)).toNat : ℕ) : ℤ) - (p.beta : ℤ) = a := by
  have h1 := abs_lt.1 ha
  have : 0 ≤ a + (p.beta : ℤ) := by linarith [h1.1]
  rw [Int.toNat_of_nonneg this]; ring

lemma decRow_rowNatQ (p : Par) (hp : PF p) (r : List ℤ) (hr : RowFit p r) : decRow p (rowNatQ p r) = r := by
  have hd := (dg_rowNatQ p hp r hr).1
  apply List.ext_getElem
  · simp [decRow, hr.1]
  · intro i h1 h2
    simp only [decRow, List.getElem_map, List.getElem_range]
    have hi : i < p.L := by simpa [decRow] using h1
    rw [hd i hi, toNat_cast_sub p _ (hr.2 i hi)]
    have : cf r i = r[i] := by
      simp [cf, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]
    exact this

end Delta5.N7acc.Q
