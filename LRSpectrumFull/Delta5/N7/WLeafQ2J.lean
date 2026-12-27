import Mathlib
import LRSpectrumFull.Delta5.N7.WLeafQ2I

/-!
# N7.WLeafQ2J: valid rows, cuts and negated rows (LEAN_WLEAFQ2, 2026-12-26)
-/

namespace Delta5.N7acc.Q
open Delta5.N7acc

/-- a table row: below `X`, extra lane exactly 1, lanes `< 2^(BE+1)` -/
def ValidRow (p : Par) (f : ℕ) : Prop :=
  f < p.X ∧ dg (2 ^ p.W) f p.L = 1 ∧ ∀ l < p.L, dg (2 ^ p.W) f l < 2 ^ (p.BE + 1)

lemma X_eq (p : Par) (hp : PF p) : p.X = p.XL * 2 ^ p.W := by
  rw [hp.hX, hp.hXL, pow_succ]

lemma X_pos (p : Par) (hp : PF p) : 0 < p.X := by rw [hp.hX]; positivity

lemma dg_zero_X (p : Par) (hp : PF p) (T r : ℕ) (hr : r < p.X) : dgT p (Nat.add (Nat.shiftLeft T p.RS) r) 0 = r := by
  unfold dgT dg
  have : Nat.add (Nat.shiftLeft T p.RS) r = T * p.X + r := by
    rw [Nat.add_eq, shl_eq, hp.hX, hp.hRS, pow_mul]
  rw [this]
  simp [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]

lemma dg_succ_X (p : Par) (hp : PF p) (T r : ℕ) (hr : r < p.X) (i : ℕ) :
    dgT p (Nat.add (Nat.shiftLeft T p.RS) r) (i + 1) = dgT p T i := by
  unfold dgT
  have : Nat.add (Nat.shiftLeft T p.RS) r = T * p.X + r := by
    rw [Nat.add_eq, shl_eq, hp.hX, hp.hRS, pow_mul]
  rw [this, dg_succ]
  congr 2
  have hXp := X_pos p hp
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ hXp, Nat.div_eq_of_lt hr, zero_add]

lemma validT_cut (p : Par) (hp : PF p) (T r : ℕ) (hT : ValidT p T) (hr : ValidRow p r) :
    ValidT p (Nat.add (Nat.shiftLeft T p.RS) r) := by
  intro i
  cases i with
  | zero => rw [dg_zero_X p hp T r hr.1]; exact Or.inr ⟨hr.2.1, hr.2.2⟩
  | succ i => rw [dg_succ_X p hp T r hr.1]; exact hT i

lemma cellT_cut (p : Par) (hp : PF p) (T r : ℕ) (hr : ValidRow p r) (x : ℕ → ℝ) :
    CellT p (Nat.add (Nat.shiftLeft T p.RS) r) x ↔ CellT p T x ∧ 0 ≤ evalRow (p.L - 1) (decRow p r) x := by
  constructor
  · intro h
    refine ⟨fun i hi => ?_, ?_⟩
    · have := h (i + 1) (by rw [dg_succ_X p hp T r hr.1]; exact hi)
      rw [dg_succ_X p hp T r hr.1] at this; exact this
    · have := h 0 (by rw [dg_zero_X p hp T r hr.1]; exact hr.2.1)
      rwa [dg_zero_X p hp T r hr.1] at this
  · rintro ⟨h1, h2⟩ i
    cases i with
    | zero => intro _; rw [dg_zero_X p hp T r hr.1]; exact h2
    | succ i => rw [dg_succ_X p hp T r hr.1]; exact h1 i

/-- digits of `x % B^n` -/
lemma dg_mod_pow (b n x l : ℕ) (hb : 0 < b) (hl : l < n) : dg b (x % b ^ n) l = dg b x l := by
  unfold dg
  have hpl : b ^ n = b ^ l * b ^ (n - l) := by rw [← pow_add]; congr 1; omega
  rw [hpl, Nat.mod_mul_right_div_self]
  have hd : b ∣ b ^ (n - l) := dvd_pow_self b (by omega)
  exact Nat.mod_mod_of_dvd _ hd

lemma facetQ_eq (p : Par) (hp : PF p) (FT i : ℕ) : facetQ p FT i = dgT p FT i := by
  unfold facetQ
  rw [show Nat.mul p.RS i = Nat.mul i p.RS from Nat.mul_comm _ _]
  exact shr_mod_eq_dgT p hp FT i

lemma validRow_rowNatQ (p : Par) (hp : PF p) (r : List ℤ) (hr : RowFit p r) : ValidRow p (rowNatQ p r) := by
  obtain ⟨hd1, hd2⟩ := dg_rowNatQ p hp r hr
  refine ⟨?_, hd2, ?_⟩
  · rw [rowNatQ_eq, X_eq p hp]
    have h1 := packQ_lt p hp r hr
    have h2 : 2 ≤ 2 ^ p.W := by have := base_gt_one p.W (by have := hp.hW; omega); omega
    nlinarith
  · intro l hl
    rw [hd1 l hl]
    exact toNat_lt_of_fit p hp _ (hr.2 l hl)

/-- the negated row of `f`: `(2β·ones - f mod XL) + XL` -/
lemma negRow_dg (p : Par) (hp : PF p) (f : ℕ) (hf : ∀ l < p.L, dg (2 ^ p.W) f l < 2 ^ (p.BE + 1)) :
    (∀ l < p.L, dg (2 ^ p.W) (p.b2ones - f % p.XL) l = 2 ^ (p.BE + 1) - dg (2 ^ p.W) f l) ∧
    p.b2ones - f % p.XL < p.XL ∧ f % p.XL ≤ p.b2ones := by
  have hB1 := base_gt_one p.W (by have := hp.hW; omega)
  have hgl : ∀ l < p.L, dg (2 ^ p.W) (f % p.XL) l = dg (2 ^ p.W) f l := by
    intro l hl; rw [hp.hXL]; exact dg_mod_pow _ _ _ _ (by positivity) hl
  have hglt : f % p.XL < (2 ^ p.W) ^ p.L := by rw [← hp.hXL]; exact Nat.mod_lt _ (by rw [hp.hXL]; positivity)
  generalize hg : f % p.XL = g at hgl hglt
  have hsum := sum_dg hB1 p.L _ hglt
  have hb2 : p.b2ones = ∑ l ∈ Finset.range p.L, 2 ^ (p.BE + 1) * (2 ^ p.W) ^ l := by
    rw [hp.hb2ones, hp.hones, hp.hbeta]; unfold onesN
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro l _; rw [pow_succ]; ring
  have hle : ∀ l ∈ Finset.range p.L, dg (2 ^ p.W) g l ≤ 2 ^ (p.BE + 1) := by
    intro l hl; rw [hgl l (Finset.mem_range.1 hl)]; exact (hf l (Finset.mem_range.1 hl)).le
  have hdiff : p.b2ones = (∑ l ∈ Finset.range p.L, (2 ^ (p.BE + 1) - dg (2 ^ p.W) g l) * (2 ^ p.W) ^ l) + g := by
    calc p.b2ones = ∑ l ∈ Finset.range p.L, 2 ^ (p.BE + 1) * (2 ^ p.W) ^ l := hb2
      _ = ∑ l ∈ Finset.range p.L, ((2 ^ (p.BE + 1) - dg (2 ^ p.W) g l) * (2 ^ p.W) ^ l + dg (2 ^ p.W) g l * (2 ^ p.W) ^ l) := by
          apply Finset.sum_congr rfl
          intro l hl
          have := hle l hl
          rw [← add_mul]; congr 1; omega
      _ = (∑ l ∈ Finset.range p.L, (2 ^ (p.BE + 1) - dg (2 ^ p.W) g l) * (2 ^ p.W) ^ l) + ∑ l ∈ Finset.range p.L, dg (2 ^ p.W) g l * (2 ^ p.W) ^ l := Finset.sum_add_distrib
      _ = _ := by rw [← hsum]
  have hsub : p.b2ones - g = ∑ l ∈ Finset.range p.L, (2 ^ (p.BE + 1) - dg (2 ^ p.W) g l) * (2 ^ p.W) ^ l := by omega
  have hdig : ∀ l < p.L, (2 ^ (p.BE + 1) - dg (2 ^ p.W) g l) < 2 ^ p.W := by
    intro l hl
    have := pow_lt_B p hp
    omega
  refine ⟨?_, ?_, ?_⟩
  · intro l hl
    rw [hsub, dg_of_sum hB1 p.L _ hdig l hl, hgl l hl]
  · rw [hsub, hp.hXL]; exact kron_lt hB1 p.L _ hdig
  · omega

end Delta5.N7acc.Q
