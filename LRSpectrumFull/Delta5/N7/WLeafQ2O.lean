import Mathlib
import LRSpectrumFull.Delta5.N7.WLeafQ2N

/-!
# N7.WLeafQ2O: the start table `T0` and its rows (LEAN_WLEAFQ2, 2026-12-26)

`tableOKQ p T0 n0 = true` gives `ValidT p T0` and `CellT p T0 x ↔ Cell nv (rowsOf p T0 n0) x`.
-/

namespace Delta5.N7acc.Q
open Delta5.N7acc

lemma X_eq_pow (p : Par) (hp : PF p) : p.X = 2 ^ p.RS := by rw [hp.hX, hp.hRS, pow_mul]

/-- slot-wise mask test -/
lemma slot_and_zero (w n M : ℕ) (hw : 1 ≤ w) (hM : M < 2 ^ w) (T : ℕ) (h : T &&& (onesN w n * M) = 0) :
    ∀ l < n, dg (2 ^ w) T l &&& M = 0 := by
  intro l hl
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.zero_testBit, Nat.testBit_and]
  by_cases hj : j < w
  · rw [testBit_dg w T l j hj]
    have h1 : (T &&& (onesN w n * M)).testBit (w * l + j) = false := by rw [h]; simp
    rw [Nat.testBit_and] at h1
    have h2 : (onesN w n * M).testBit (w * l + j) = M.testBit j := by
      rw [← testBit_dg w _ l j hj, dg_onesN_mul w n M hw hM l hl]
    rw [h2] at h1; exact h1
  · have : dg (2 ^ w) T l < 2 ^ w := dg_lt (by positivity) _ _
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le this (Nat.pow_le_pow_right (by norm_num) (by omega)))]
    simp

/-- slot-wise mask test, set bits -/
lemma slot_and_eq (w n M : ℕ) (hw : 1 ≤ w) (hM : M < 2 ^ w) (T : ℕ) (h : T &&& (onesN w n * M) = onesN w n * M) :
    ∀ l < n, dg (2 ^ w) T l &&& M = M := by
  intro l hl
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and]
  by_cases hj : j < w
  · rw [testBit_dg w T l j hj]
    have h1 := congrArg (fun z => z.testBit (w * l + j)) h
    simp only [Nat.testBit_and] at h1
    have h2 : (onesN w n * M).testBit (w * l + j) = M.testBit j := by
      rw [← testBit_dg w _ l j hj, dg_onesN_mul w n M hw hM l hl]
    rw [h2] at h1
    cases hT : T.testBit (w * l + j) <;> cases hMj : M.testBit j <;> simp_all
  · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hM (Nat.pow_le_pow_right (by norm_num) (by omega)))]
    simp

lemma lane_extra_one (p : Par) (hp : PF p) (f : ℕ)
    (hm2 : f &&& ((2 ^ p.W - 2) * p.XL) = 0) (hm3 : f &&& p.XL = p.XL) : dg (2 ^ p.W) f p.L = 1 := by
  have hW := hp.hW
  have hxl : p.XL = 2 ^ (p.W * p.L) := by rw [hp.hXL, pow_mul]
  have hlt2 : dg (2 ^ p.W) f p.L < 2 ^ 1 := by
    apply Nat.lt_pow_two_of_testBit
    intro i hi
    by_cases hiw : i < p.W
    · rw [testBit_dg p.W f p.L i hiw]
      have h1 : (f &&& ((2 ^ p.W - 2) * p.XL)).testBit (p.W * p.L + i) = false := by rw [hm2]; simp
      rw [Nat.testBit_and] at h1
      have h2 : ((2 ^ p.W - 2) * p.XL).testBit (p.W * p.L + i) = true := by
        rw [hxl, ← Nat.shiftLeft_eq, Nat.testBit_shiftLeft]
        have := testBit_pow2_sub p.W 1 i hi hiw
        simpa using this
      rw [h2] at h1; simpa using h1
    · exact Nat.testBit_lt_two_pow (lt_of_lt_of_le (dg_lt (by positivity) _ _) (Nat.pow_le_pow_right (by norm_num) (by omega)))
  have hbit : f.testBit (p.W * p.L) = true := by
    have h1 := congrArg (fun z => z.testBit (p.W * p.L)) hm3
    simp only [Nat.testBit_and] at h1
    have h2 : p.XL.testBit (p.W * p.L) = true := by rw [hxl, Nat.testBit_two_pow]; simp
    rw [h2] at h1
    simpa using h1
  have hge : 1 ≤ dg (2 ^ p.W) f p.L := by
    have : (dg (2 ^ p.W) f p.L).testBit 0 = true := by
      rw [testBit_dg p.W f p.L 0 (by omega)]; simpa using hbit
    have := Nat.ge_two_pow_of_testBit this
    simpa using this
  omega

lemma tableOK_struct (p : Par) (hp : PF p) (T n : ℕ) (h : tableOKQ p T n = true) :
    (∀ i < n, dg (2 ^ p.W) (dgT p T i) p.L = 1 ∧ ∀ l < p.L, dg (2 ^ p.W) (dgT p T i) l < 2 ^ (p.BE + 1)) ∧
      (∀ i, n ≤ i → dgT p T i = 0) := by
  have hB1 := base_gt_one p.W (by have := hp.hW; omega)
  have hXpos := X_pos p hp
  have hRSge : 1 ≤ p.RS := by rw [hp.hRS]; have := hp.hL1; have := hp.hW; nlinarith
  unfold tableOKQ at h
  simp only [Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at h
  obtain ⟨⟨⟨⟨hpar, hTlt⟩, hm1⟩, hm2⟩, hm3⟩ := h
  have hXb : (2 : ℕ) ^ p.RS = p.X := (X_eq_pow p hp).symm
  have hX2 : 2 ≤ p.X := by
    rw [hp.hX]
    calc 2 ≤ 2 ^ p.W := by omega
      _ = (2 ^ p.W) ^ 1 := by simp
      _ ≤ (2 ^ p.W) ^ (p.L + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hones : Nat.div (Nat.sub (Nat.pow p.X n) 1) (Nat.sub p.X 1) = onesN p.RS n := by
    rw [onesN_eq p.RS n hRSge, hXb]
    rfl
  rw [hones] at hm1 hm2 hm3
  have hTlt' : T < p.X ^ n := hTlt
  have hBXL : 2 ^ p.W * p.XL = p.X := by rw [X_eq p hp]; ring
  have hone_lt : onesN p.W p.L < (2 ^ p.W) ^ p.L := by
    have := kron_lt hB1 p.L (fun _ => 1) (fun _ _ => by omega)
    simpa [onesN] using this
  have hMlt : 2 ^ p.W - 2 ^ (p.BE + 1) < 2 ^ p.W := Nat.sub_lt (by positivity) (by positivity)
  have hM1 : p.hiG < 2 ^ p.RS := by
    rw [hXb, hp.hhiG, hp.hones, X_eq p hp, hp.hXL]
    calc onesN p.W p.L * (2 ^ p.W - 2 ^ (p.BE + 1)) ≤ onesN p.W p.L * 2 ^ p.W := Nat.mul_le_mul_left _ hMlt.le
      _ < (2 ^ p.W) ^ p.L * 2 ^ p.W := Nat.mul_lt_mul_of_pos_right hone_lt (by positivity)
  have hM2 : (2 ^ p.W - 2) * p.XL < 2 ^ p.RS := by
    rw [hXb, ← hBXL, hp.hXL]
    apply Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
  have hM3 : p.XL < 2 ^ p.RS := by
    rw [hXb, X_eq p hp]
    have : 1 < 2 ^ p.W := hB1
    nlinarith [Nat.pos_of_ne_zero (by rw [hp.hXL]; positivity : p.XL ≠ 0)]
  have hm1' : T &&& (onesN p.RS n * p.hiG) = 0 := hm1
  have hm2' : T &&& (onesN p.RS n * ((2 ^ p.W - 2) * p.XL)) = 0 := by rw [← hp.hB]; exact hm2
  have hm3' : T &&& (onesN p.RS n * p.XL) = onesN p.RS n * p.XL := hm3
  have s1 := slot_and_zero p.RS n p.hiG hRSge hM1 T hm1'
  have s2 := slot_and_zero p.RS n _ hRSge (by rw [← hp.hB] at hM2; exact hM2) T (by rw [hp.hB]; exact hm2')
  have s3 := slot_and_eq p.RS n p.XL hRSge hM3 T hm3'
  refine ⟨?_, ?_⟩
  · intro i hi
    refine ⟨?_, ?_⟩
    · have e : dgT p T i = dg (2 ^ p.RS) T i := by unfold dgT; rw [hXb]
      rw [e]
      have a2 := s2 i hi
      have a3 := s3 i hi
      rw [hp.hB] at a2
      exact lane_extra_one p hp _ a2 a3
    · intro l hl
      have e : dgT p T i = dg (2 ^ p.RS) T i := by unfold dgT; rw [hXb]
      rw [e]
      have a1 := s1 i hi
      have : dg (2 ^ p.RS) T i &&& (onesN p.W p.L * (2 ^ p.W - 2 ^ (p.BE + 1))) = 0 := by
        rw [← hp.hones, ← hp.hhiG]; exact a1
      exact mask_lt p.W p.L (2 ^ p.W - 2 ^ (p.BE + 1)) (p.BE + 1) (by have := hp.hW; omega) hMlt
        (fun j hj hjw => testBit_pow2_sub _ _ _ hj hjw) (by have := hp.hBE; omega) _ this l hl
  · intro i hi
    unfold dgT dg
    have : T / p.X ^ i = 0 := Nat.div_eq_of_lt (lt_of_lt_of_le hTlt' (Nat.pow_le_pow_right (by omega) (by omega)))
    rw [this]; simp

lemma tableOK_valid (p : Par) (hp : PF p) (T n : ℕ) (h : tableOKQ p T n = true) : ValidT p T := by
  obtain ⟨h1, h2⟩ := tableOK_struct p hp T n h
  intro i
  by_cases hi : i < n
  · exact Or.inr (h1 i hi)
  · exact Or.inl (h2 i (by omega))

/-- the rows of the start table, one per slot -/
def rowsOf (p : Par) (T n : ℕ) : List (List ℤ) := (List.range n).map fun i => decRow p (dgT p T i)

lemma cellT_iff_rows (p : Par) (hp : PF p) (T n : ℕ) (h : tableOKQ p T n = true) (x : ℕ → ℝ) :
    CellT p T x ↔ Cell (p.L - 1) (rowsOf p T n) x := by
  obtain ⟨h1, h2⟩ := tableOK_struct p hp T n h
  constructor
  · intro hc r hr
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hr
    exact hc i (h1 i (List.mem_range.1 hi)).1
  · intro hc i hi
    have hin : i < n := by
      by_contra hn
      have := h2 i (by omega)
      rw [this] at hi
      simp [dg] at hi
    exact hc _ (List.mem_map.2 ⟨i, List.mem_range.2 hin, rfl⟩)

end Delta5.N7acc.Q
