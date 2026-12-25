import LRSpectrumFull.Delta5.New.A.Basic

/-!
# New.A.Sep: Lemma SEP (K6_ROUTE_B/PROOFS.md sec. 3), interval form

`NoGap P g`: the points `P i` (on `R/Z`) leave no open gap of length `g`, i.e. every open arc `(c, c + g)`
contains some `P i + k`. (The paper's "all circular gaps `< g`".)

Formalized here (`sep_point`): if `n` points, one of them `≡ 0`, have `NoGap` with `0 < g`, `(n-1) g < 1`, then for
every point `P j` there is a rank `k ∈ [1, n-1]` with `fract (P j) ∈ J_k := (1 - (n-k) g, k g)`; moreover
`J_k ⊂ (0,1)`, `|J_k| = n g - 1`, and `J_k`, `J_k'` (`k < k'`) are separated by `≥ 1 - (n-1) g` (`sep_intervals`).
The paper's `I_k = (max(k(1-(n-1)g), 1-(n-k)g), min(kg, 1-(n-k)(1-(n-1)g)))` is EQUAL to `J_k` whenever
`n g ≥ 1` (`sep_Ik_eq_Jk`: the extra bounds are never active), so `sep_point` is the paper's per-point
statement. NOT formalized: the packaging as disjoint permutation boxes `B_π` (it needs distinct ranks for
distinct points); Theorem CORNER does not use it.
-/

open CoveringAtInfinity

namespace Delta5.New.A

/-- no open gap of length `g` among the points `P i` mod 1 -/
def NoGap {m : ℕ} (P : Fin m → ℝ) (g : ℝ) : Prop :=
  ∀ c : ℝ, ∃ i, ∃ k : ℤ, c < P i + k ∧ P i + k < c + g

/-- counting lemma: an interval in which every open subinterval of length `g` meets `F` is shorter than
`(#(F ∩ (a,b)) + 1) g`. -/
theorem len_lt_of_noGap (g : ℝ) (hg : 0 < g) : ∀ (n : ℕ) (F : Finset ℝ) (a b : ℝ),
    (F.filter (fun q => a < q ∧ q < b)).card ≤ n →
    (∀ c, a ≤ c → c + g ≤ b → ∃ q ∈ F, c < q ∧ q < c + g) →
    b - a < ((n : ℝ) + 1) * g := by
  intro n
  induction n with
  | zero =>
    intro F a b hc hF
    by_contra hlt
    push_neg at hlt
    obtain ⟨q, hq, h1, h2⟩ := hF a le_rfl (by push_cast at hlt; linarith)
    have : q ∈ F.filter (fun q => a < q ∧ q < b) := by
      simp only [Finset.mem_filter]; exact ⟨hq, h1, by push_cast at hlt; linarith⟩
    have := Finset.card_pos.2 ⟨q, this⟩
    omega
  | succ n ih =>
    intro F a b hc hF
    by_cases hlt : b - a < g
    · push_cast; nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    push_neg at hlt
    obtain ⟨q, hq, h1, h2⟩ := hF a le_rfl (by linarith)
    have hsub : F.filter (fun r => q < r ∧ r < b) ⊂ F.filter (fun r => a < r ∧ r < b) := by
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨q, ?_, ?_⟩
        · simp only [Finset.mem_filter]; exact ⟨hq, h1, by linarith⟩
        · simp
      · intro r hr
        simp only [Finset.mem_filter] at hr ⊢
        exact ⟨hr.1, by linarith [hr.2.1], hr.2.2⟩
    have hcard := Finset.card_lt_card hsub
    have := ih F q b (by omega) (fun c hc1 hc2 => hF c (by linarith) hc2)
    push_cast at this ⊢
    nlinarith

lemma fract_eq_of_mem {y : ℝ} {k : ℤ} (h0 : 0 ≤ y + k) (h1 : y + k < 1) : Int.fract y = y + k := by
  rw [Int.fract_eq_iff]
  exact ⟨h0, h1, -k, by push_cast; ring⟩

/-- **Lemma SEP (interval form).** `j ≠ i0`: the point `P j` is not the reference point `0` itself. -/
theorem sep_point {n : ℕ} (P : Fin n → ℝ) (g : ℝ) (hg : 0 < g) (hgn : ((n : ℝ) - 1) * g < 1)
    (i0 : Fin n) (h0 : P i0 = 0) (hN : NoGap P g) (j : Fin n) (hj : j ≠ i0) :
    ∃ k : ℕ, 1 ≤ k ∧ k + 1 ≤ n ∧ 1 - ((n : ℝ) - k) * g < Int.fract (P j) ∧
      Int.fract (P j) < (k : ℝ) * g := by
  classical
  set F : Finset ℝ := Finset.univ.image (fun i => Int.fract (P i)) with hFdef
  set y := Int.fract (P j) with hy
  have hF0 : (0 : ℝ) ∈ F := by
    rw [hFdef, Finset.mem_image]; exact ⟨i0, Finset.mem_univ _, by rw [h0]; simp⟩
  have hFy : y ∈ F := by
    rw [hFdef, Finset.mem_image]; exact ⟨j, Finset.mem_univ _, rfl⟩
  have hFcard : F.card ≤ n := by
    rw [hFdef]; exact le_trans Finset.card_image_le (by simp)
  have hgapF : ∀ c, 0 ≤ c → c + g ≤ 1 → ∃ q ∈ F, c < q ∧ q < c + g := by
    intro c hc1 hc2
    obtain ⟨i, k, h1, h2⟩ := hN c
    refine ⟨Int.fract (P i), ?_, ?_⟩
    · rw [hFdef, Finset.mem_image]; exact ⟨i, Finset.mem_univ _, rfl⟩
    · rw [fract_eq_of_mem (by linarith) (by linarith)]; exact ⟨h1, h2⟩
  have hy0 : 0 ≤ y := Int.fract_nonneg _
  have hy1 : y < 1 := Int.fract_lt_one _
  have hn2 : 2 ≤ n := by
    have h1 := i0.2; have h2 := j.2
    have : (i0 : ℕ) ≠ j := fun h => hj (Fin.ext h.symm)
    omega
  rcases eq_or_lt_of_le hy0 with hyz | hypos
  · -- y = 0: two indices share the value 0, so F has at most n - 1 elements
    exfalso
    have hFc : F.card ≤ n - 1 := by
      have hsub : F ⊆ (Finset.univ.erase j).image (fun i => Int.fract (P i)) := by
        intro q hq
        rw [hFdef, Finset.mem_image] at hq
        obtain ⟨i, _, rfl⟩ := hq
        rw [Finset.mem_image]
        by_cases hij : i = j
        · refine ⟨i0, Finset.mem_erase.2 ⟨Ne.symm hj, Finset.mem_univ _⟩, ?_⟩
          rw [hij, ← hy, ← hyz, h0]; simp
        · exact ⟨i, Finset.mem_erase.2 ⟨hij, Finset.mem_univ _⟩, rfl⟩
      refine le_trans (Finset.card_le_card hsub) (le_trans Finset.card_image_le ?_)
      rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; simp
    have hsub : F.filter (fun q => 0 < q ∧ q < 1) ⊆ F.erase 0 := by
      intro q hq; simp only [Finset.mem_filter] at hq
      exact Finset.mem_erase.2 ⟨ne_of_gt hq.2.1, hq.1⟩
    have hc : (F.filter (fun q => 0 < q ∧ q < 1)).card ≤ n - 2 := by
      have := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hF0] at this
      omega
    have := len_lt_of_noGap g hg (n - 2) F 0 1 hc (fun c h1 h2 => hgapF c h1 (by linarith))
    have e : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by rw [Nat.cast_sub hn2]; push_cast; ring
    rw [e] at this
    linarith
  · -- 0 < y < 1
    set m1 := (F.filter (fun q => 0 < q ∧ q < y)).card with hm1
    set m2 := (F.filter (fun q => y < q ∧ q < 1)).card with hm2
    have hdisj : Disjoint (F.filter (fun q => 0 < q ∧ q < y)) (F.filter (fun q => y < q ∧ q < 1)) := by
      rw [Finset.disjoint_left]
      intro q h1 h2
      simp only [Finset.mem_filter] at h1 h2
      linarith [h1.2.2, h2.2.1]
    have hsub : F.filter (fun q => 0 < q ∧ q < y) ∪ F.filter (fun q => y < q ∧ q < 1) ⊆
        (F.erase 0).erase y := by
      intro q hq
      rw [Finset.mem_union] at hq
      simp only [Finset.mem_filter] at hq
      rcases hq with h | h
      · exact Finset.mem_erase.2 ⟨ne_of_lt h.2.2, Finset.mem_erase.2 ⟨ne_of_gt h.2.1, h.1⟩⟩
      · exact Finset.mem_erase.2 ⟨ne_of_gt h.2.1, Finset.mem_erase.2 ⟨by linarith [h.2.1], h.1⟩⟩
    have hsum : m1 + m2 ≤ n - 2 := by
      have := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hdisj] at this
      have hy' : y ∈ F.erase 0 := Finset.mem_erase.2 ⟨ne_of_gt hypos, hFy⟩
      rw [Finset.card_erase_of_mem hy', Finset.card_erase_of_mem hF0] at this
      omega
    have hL := len_lt_of_noGap g hg m1 F 0 y le_rfl (fun c h1 h2 => hgapF c h1 (by linarith))
    have hR := len_lt_of_noGap g hg m2 F y 1 le_rfl (fun c h1 h2 => hgapF c (by linarith) h2)
    refine ⟨m1 + 1, by omega, by omega, ?_, ?_⟩
    · have hc : ((m2 : ℕ) : ℝ) ≤ (n : ℝ) - 2 - m1 := by
        have : m2 ≤ n - 2 - m1 := by omega
        have h' : ((n - 2 - m1 : ℕ) : ℝ) = (n : ℝ) - 2 - m1 := by
          rw [Nat.cast_sub (by omega), Nat.cast_sub hn2]; push_cast; ring
        rw [← h']; exact_mod_cast this
      push_cast
      nlinarith
    · push_cast; linarith

/-- the intervals `J_k = (1 - (n-k) g, k g)`: inside `(0,1)`, width `n g - 1`, separated by `1 - (n-1) g`. -/
theorem sep_intervals (n : ℕ) (g : ℝ) (hg : 0 < g) (hgn : ((n : ℝ) - 1) * g < 1) :
    (∀ k : ℕ, 1 ≤ k → k + 1 ≤ n → 0 < 1 - ((n : ℝ) - k) * g ∧ (k : ℝ) * g < 1 ∧
      (k : ℝ) * g - (1 - ((n : ℝ) - k) * g) = n * g - 1) ∧
    (∀ k k' : ℕ, k < k' → 1 - ((n : ℝ) - k') * g - (k : ℝ) * g ≥ 1 - ((n : ℝ) - 1) * g) := by
  refine ⟨fun k hk1 hk2 => ⟨?_, ?_, by ring⟩, fun k k' hkk => ?_⟩
  · have : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    nlinarith
  · have : (k : ℝ) + 1 ≤ n := by exact_mod_cast hk2
    nlinarith
  · have : (k : ℝ) + 1 ≤ k' := by exact_mod_cast hkk
    nlinarith

/-- the paper's `I_k` equals `J_k`: the extra bounds in its `max`/`min` are never active (`n g ≥ 1`). -/
theorem sep_Ik_eq_Jk (n k : ℕ) (g : ℝ) (hk1 : 1 ≤ k) (hk2 : k + 1 ≤ n) (hng : 1 ≤ (n : ℝ) * g) :
    max ((k : ℝ) * (1 - ((n : ℝ) - 1) * g)) (1 - ((n : ℝ) - k) * g) = 1 - ((n : ℝ) - k) * g ∧
    min ((k : ℝ) * g) (1 - ((n : ℝ) - k) * (1 - ((n : ℝ) - 1) * g)) = (k : ℝ) * g := by
  have h1 : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have h2 : (k : ℝ) + 1 ≤ n := by exact_mod_cast hk2
  constructor
  · apply max_eq_right
    have e : (k : ℝ) * (1 - ((n : ℝ) - 1) * g) - (1 - ((n : ℝ) - k) * g) = ((k : ℝ) - 1) * (1 - n * g) := by ring
    nlinarith
  · apply min_eq_left
    have e : 1 - ((n : ℝ) - k) * (1 - ((n : ℝ) - 1) * g) - (k : ℝ) * g = ((n : ℝ) - 1 - k) * (n * g - 1) := by ring
    nlinarith

end Delta5.New.A
