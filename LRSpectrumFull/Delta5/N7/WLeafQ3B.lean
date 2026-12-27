import Mathlib
import LRSpectrumFull.Delta5.N7.WLeafQ3A

/-!
# N7.WLeafQ3B: packed pair facets (LEAN_WLEAFQ3, 2026-12-26)

Balanced uniqueness of base-`B` digits, the packed pair row `up - low - jf` (as Nat arithmetic on packed rows, with runtime
lane checks), the table-append invariant.  Part of the fast reader `readWitQ3` (WLeafQ3C).
-/

namespace Delta5.N7acc.Q
open Delta5.N7acc

/-- balanced uniqueness of digits -/
lemma bal_uniq (B : ℤ) (hB : 0 < B) : ∀ (n : ℕ) (e : ℕ → ℤ), (∀ l < n, |e l| < B) →
    ∑ l ∈ Finset.range n, e l * B ^ l = 0 → ∀ l < n, e l = 0 := by
  intro n
  induction n with
  | zero => intro e _ _ l hl; omega
  | succ n ih =>
    intro e he hs l hl
    rw [Finset.sum_range_succ'] at hs
    have h1 : ∑ i ∈ Finset.range n, e (i + 1) * B ^ (i + 1) = B * ∑ i ∈ Finset.range n, e (i + 1) * B ^ i := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
    rw [h1] at hs
    simp only [pow_zero, mul_one] at hs
    have h0 : e 0 = 0 := by
      have hc : e 0 = B * (-(∑ i ∈ Finset.range n, e (i + 1) * B ^ i)) := by linarith
      generalize -(∑ i ∈ Finset.range n, e (i + 1) * B ^ i) = c at hc
      have hb := abs_lt.1 (he 0 (by omega))
      have hc1 : c < 1 := by by_contra h; push Not at h; nlinarith
      have hc2 : -1 < c := by by_contra h; push Not at h; nlinarith
      have : c = 0 := by omega
      rw [hc, this]; ring
    rcases Nat.eq_zero_or_pos l with rfl | hl0
    · exact h0
    · rw [h0] at hs
      have h2 : ∑ i ∈ Finset.range n, e (i + 1) * B ^ i = 0 := by
        have : B * ∑ i ∈ Finset.range n, e (i + 1) * B ^ i = 0 := by linarith
        rcases mul_eq_zero.1 this with h | h
        · exact absurd h (ne_of_gt hB)
        · exact h
      have := ih (fun i => e (i + 1)) (fun i hi => he (i + 1) (by omega)) h2 (l - 1) (by omega)
      simpa [Nat.sub_add_cancel hl0] using this

lemma length_mk (nv : ℕ) (g : ℕ → ℤ) : (mk nv g).length = nv + 1 := by simp [mk]

lemma packQ_cast (p : Par) (hp : PF p) (r : List ℤ) (hr : RowFit p r) :
    ((packQ p r : ℕ) : ℤ) = ∑ l ∈ Finset.range p.L, (cf r l + (p.beta : ℤ)) * ((2 : ℤ) ^ p.W) ^ l := by
  rw [packQ_sum]; push_cast
  apply Finset.sum_congr rfl
  intro l hl
  have hl' := Finset.mem_range.1 hl
  have h1 := abs_lt.1 (hr.2 l hl')
  have h2 : 0 ≤ r.getD l 0 + (p.beta : ℤ) := by
    have : cf r l = r.getD l 0 := rfl
    linarith [h1.1]
  rw [Int.toNat_of_nonneg h2]; rfl

lemma b2ones_cast (p : Par) (hp : PF p) :
    ((p.b2ones : ℕ) : ℤ) = ∑ l ∈ Finset.range p.L, (2 * (p.beta : ℤ)) * ((2 : ℤ) ^ p.W) ^ l := by
  rw [hp.hb2ones, hp.hones]; unfold onesN
  push_cast
  rw [Finset.mul_sum]

/-- packed `up - low - jf` -/
def pairR (p : Par) (lo u jf : ℕ) : ℕ := Nat.sub (Nat.sub (Nat.add u p.b2ones) lo) jf

def pairOK (p : Par) (lo u jf : ℕ) : Bool :=
  Nat.ble (Nat.add lo jf) (Nat.add u p.b2ones) && Nat.blt (pairR p lo u jf) p.XL &&
    rowOKQ p (pairR p lo u jf) && rowOKQ p (negRowQ p (pairR p lo u jf))

set_option maxHeartbeats 2000000 in
theorem pair_pack (p : Par) (hp : PF p) (nv : ℕ) (hL : p.L = nv + 1) (a b c : List ℤ)
    (ha : RowFit p a) (hb : RowFit p b) (hc : RowFit p c)
    (hok : pairOK p (packQ p a) (packQ p b) (packQ p c) = true) :
    RowFit p (pr nv a b c) ∧ pairR p (packQ p a) (packQ p b) (packQ p c) = packQ p (pr nv a b c) := by
  unfold pairOK at hok
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hok
  obtain ⟨⟨⟨hle, hlt⟩, hok1⟩, hok2⟩ := hok
  obtain ⟨R, hRdef⟩ : ∃ R, R = pairR p (packQ p a) (packQ p b) (packQ p c) := ⟨_, rfl⟩
  rw [← hRdef] at hlt hok1 hok2 ⊢
  have hW := hp.hW
  have hB1 := base_gt_one p.W (by omega)
  have hRz : (R : ℤ) = (packQ p b : ℤ) + (p.b2ones : ℤ) - (packQ p a : ℤ) - (packQ p c : ℤ) := by
    have h1 : R = Nat.sub (Nat.sub (Nat.add (packQ p b) p.b2ones) (packQ p a)) (packQ p c) := hRdef
    simp only [Nat.sub_eq, Nat.add_eq] at h1 hle
    omega
  set Bz : ℤ := (2 : ℤ) ^ p.W with hBz
  have hBzpos : 0 < Bz := by positivity
  have hsum : (R : ℤ) = ∑ l ∈ Finset.range p.L,
      (cf b l - cf a l - cf c l + (p.beta : ℤ)) * Bz ^ l := by
    rw [hRz, packQ_cast p hp a ha, packQ_cast p hp b hb, packQ_cast p hp c hc, b2ones_cast p hp]
    have e : ∀ l, (cf b l - cf a l - cf c l + (p.beta : ℤ)) * Bz ^ l =
        (cf b l + (p.beta : ℤ)) * Bz ^ l + (2 * (p.beta : ℤ)) * Bz ^ l - (cf a l + (p.beta : ℤ)) * Bz ^ l
          - (cf c l + (p.beta : ℤ)) * Bz ^ l := by intro l; ring
    simp only [e, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rfl
  have hdl := rowOK_lanes p hp R hok1
  have hRlt : R < (2 ^ p.W) ^ p.L := by rw [← hp.hXL]; exact hlt
  have hRs := sum_dg hB1 p.L R hRlt
  have hRsz : (R : ℤ) = ∑ l ∈ Finset.range p.L, ((dg (2 ^ p.W) R l : ℕ) : ℤ) * Bz ^ l := by
    have := congrArg (Nat.cast : ℕ → ℤ) hRs
    rw [Nat.cast_sum] at this
    simpa [hBz] using this
  -- bounds
  have hbe : (p.beta : ℤ) = 2 ^ p.BE := by rw [hp.hbeta]; push_cast; ring
  have hbpos : (0 : ℤ) < p.beta := by rw [hbe]; positivity
  have hBig : (8 : ℤ) * p.beta ≤ Bz := by
    have h1 : 2 ^ (p.BE + 3) ≤ 2 ^ p.W := Nat.pow_le_pow_right (by norm_num) (by have := hp.hBE; omega)
    have h2 : ((2 ^ (p.BE + 3) : ℕ) : ℤ) ≤ ((2 ^ p.W : ℕ) : ℤ) := by exact_mod_cast h1
    push_cast at h2
    rw [hBz, hbe]
    calc (8 : ℤ) * 2 ^ p.BE = 2 ^ (p.BE + 3) := by ring
      _ ≤ 2 ^ p.W := h2
  have hd2 : ∀ l < p.L, ((dg (2 ^ p.W) R l : ℕ) : ℤ) < 2 * p.beta := by
    intro l hl
    have := hdl l hl
    have h3 : ((dg (2 ^ p.W) R l : ℕ) : ℤ) < ((2 ^ (p.BE + 1) : ℕ) : ℤ) := by exact_mod_cast this
    push_cast at h3
    rw [hbe]; linarith [h3, pow_succ (2 : ℤ) p.BE]
  have hdig : ∀ l < p.L, ((dg (2 ^ p.W) R l : ℕ) : ℤ) = cf b l - cf a l - cf c l + (p.beta : ℤ) := by
    have hz : ∑ l ∈ Finset.range p.L, (((dg (2 ^ p.W) R l : ℕ) : ℤ) - (cf b l - cf a l - cf c l + (p.beta : ℤ))) * Bz ^ l = 0 := by
      simp only [sub_mul, Finset.sum_sub_distrib]
      rw [← hRsz, ← hsum]; ring
    intro l hl
    have := bal_uniq Bz hBzpos p.L _ (by
      intro l hl
      have h1 := abs_lt.1 (ha.2 l hl)
      have h2 := abs_lt.1 (hb.2 l hl)
      have h3 := abs_lt.1 (hc.2 l hl)
      have h4 := hd2 l hl
      have h5 : (0 : ℤ) ≤ ((dg (2 ^ p.W) R l : ℕ) : ℤ) := by positivity
      rw [abs_lt]
      constructor <;> linarith) hz l hl
    linarith
  -- lower bound from the negated row
  have hneg : ∀ l < p.L, 1 ≤ dg (2 ^ p.W) R l := by
    intro l hl
    obtain ⟨hd, _, _⟩ := negRow_dg p hp R hdl
    have hnf : negRowQ p R = (p.b2ones - R % p.XL) + p.XL := rfl
    have e2 : dg (2 ^ p.W) (negRowQ p R) l = dg (2 ^ p.W) (p.b2ones - R % p.XL) l := by
      rw [hnf, hp.hXL]; exact dg_add_pow_low _ _ _ _ (by positivity) hl
    have h1 := rowOK_lanes p hp _ hok2 l hl
    rw [e2, hd l hl] at h1
    have h2 := hdl l hl
    omega
  have hfit : RowFit p (pr nv a b c) := by
    refine ⟨?_, ?_⟩
    · unfold pr; rw [length_mk]; omega
    · intro l hl
      have hl' : l < nv + 1 := by omega
      have : cf (pr nv a b c) l = cf b l - cf a l - cf c l := by unfold pr; exact cf_mk _ _ _ hl'
      rw [this, abs_lt]
      have h1 := hdig l hl
      have h2 := hd2 l hl
      have h3 : (1 : ℤ) ≤ ((dg (2 ^ p.W) R l : ℕ) : ℤ) := by exact_mod_cast hneg l hl
      constructor <;> linarith
  refine ⟨hfit, ?_⟩
  -- R = packQ (pr ...)
  have hdp := dg_packQ p hp _ hfit
  have hRP := sum_dg hB1 p.L (packQ p (pr nv a b c)) (by rw [← hp.hXL]; exact packQ_lt p hp _ hfit)
  rw [hRs]
  conv_rhs => rw [hRP]
  apply Finset.sum_congr rfl
  intro l hl
  have hl' := Finset.mem_range.1 hl
  rw [hdp l hl']
  congr 1
  have hl2 : l < nv + 1 := by omega
  have : cf (pr nv a b c) l = cf b l - cf a l - cf c l := by unfold pr; exact cf_mk _ _ _ hl2
  rw [this]
  have := hdig l hl'
  omega

/-! ### the table-append invariant -/

def addRow (p : Par) (st : ℕ × ℕ) (x : ℕ) : ℕ × ℕ :=
  (Nat.add st.1 (Nat.shiftLeft x (Nat.mul p.RS st.2)), Nat.succ st.2)

structure TabInv (p : Par) (T c : ℕ) (xs : List ℕ) : Prop where
  len : c = xs.length
  lt : T < p.X ^ c
  small : ∀ x ∈ xs, x < p.X
  dig : ∀ i < c, dg p.X T i = xs.getD i 0

lemma dg_add_mul_low (b T x c i : ℕ) (hb : 0 < b) (hi : i < c) : dg b (T + x * b ^ c) i = dg b T i := by
  unfold dg
  obtain ⟨k, hk⟩ : ∃ k, c = i + k + 1 := ⟨c - i - 1, by omega⟩
  have e1 : T + x * b ^ c = T + b ^ i * (x * b ^ (k + 1)) := by
    rw [hk, show i + k + 1 = i + (k + 1) by ring, pow_add]; ring
  rw [e1, Nat.add_mul_div_left _ _ (by positivity)]
  have : x * b ^ (k + 1) = b * (x * b ^ k) := by rw [pow_succ]; ring
  rw [this, Nat.add_mul_mod_self_left]

lemma dg_add_mul_top (b T x c : ℕ) (hb : 1 < b) (hT : T < b ^ c) (hx : x < b) : dg b (T + x * b ^ c) c = x := by
  unfold dg
  have : (T + x * b ^ c) / b ^ c = x := by
    rw [Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hT]; simp
  rw [this, Nat.mod_eq_of_lt hx]

lemma addRow_eq (p : Par) (hp : PF p) (st : ℕ × ℕ) (x : ℕ) :
    (addRow p st x).1 = st.1 + x * p.X ^ st.2 ∧ (addRow p st x).2 = st.2 + 1 := by
  refine ⟨?_, rfl⟩
  show Nat.add st.1 (Nat.shiftLeft x (Nat.mul p.RS st.2)) = _
  rw [Nat.add_eq, shl_eq, X_eq_pow p hp, ← pow_mul]
  simp [mul_comm]

lemma tabInv_nil (p : Par) : TabInv p 0 0 [] := ⟨rfl, by simp, by simp, by simp⟩

lemma tabInv_add (p : Par) (hp : PF p) (T c : ℕ) (xs : List ℕ) (h : TabInv p T c xs) (x : ℕ) (hx : x < p.X) :
    TabInv p (addRow p (T, c) x).1 (addRow p (T, c) x).2 (xs ++ [x]) := by
  obtain ⟨e1, e2⟩ := addRow_eq p hp (T, c) x
  simp only [] at e1 e2
  have hX1 : 1 < p.X := by
    rw [hp.hX]; exact lt_of_lt_of_le (base_gt_one p.W (by have := hp.hW; omega)) (by
      calc 2 ^ p.W = (2 ^ p.W) ^ 1 := by simp
        _ ≤ (2 ^ p.W) ^ (p.L + 1) := Nat.pow_le_pow_right (by have := base_gt_one p.W (by have := hp.hW; omega); omega) (by omega))
  rw [e1, e2]
  refine ⟨by simp [h.len], ?_, ?_, ?_⟩
  · rw [pow_succ]
    have := h.lt
    nlinarith [Nat.pos_of_ne_zero (by positivity : p.X ^ c ≠ 0)]
  · intro y hy
    rcases List.mem_append.1 hy with h1 | h1
    · exact h.small y h1
    · simp at h1; rw [h1]; exact hx
  · intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi' | rfl
    · rw [dg_add_mul_low _ _ _ _ _ (by omega) hi', h.dig i hi']
      rw [List.getD_append _ _ _ _ (by rw [← h.len]; exact hi')]
    · rw [dg_add_mul_top _ _ _ _ hX1 h.lt hx]
      rw [List.getD_append_right _ _ _ _ (by rw [← h.len])]
      simp [h.len]

end Delta5.N7acc.Q
