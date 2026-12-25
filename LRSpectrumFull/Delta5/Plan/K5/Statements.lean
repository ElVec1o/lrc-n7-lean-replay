import LRSpectrumFull.Delta5.N7K4.Assemble
import LRSpectrumFull.Delta5.Packed.S7C

/-!
# Plan.K5.Statements: the K = 5 part of `riffordN 7 ≤ 2` (design skeleton, LEAN_PLAN_K5, 2026-12-24)

Stand-alone design file: imported by no existing module; contains no `sorry`.
Open pieces are `Prop` definitions (`…Hyp`, `…Stmt`); everything below them is PROVED here:

* `K5_of_slabs`  : the K = 5 target from the nine slab statements (`K5Slab lo hi`, `K5SlabInf 32`).
* `slab_of_box`  : a slab statement from a packed box theorem with the region list `slabCons lo hi`
                   (one parametric lemma for every zg slab: no per-slab glue).
* `k5_split`     : `(big w).card = 5` for sorted `w` gives `w 1 < 8 ≤ w 2`.

Vocabulary: `u : ℕ → ℝ`, `u 0 = 1` the clock, `u 1 ≤ … ≤ u 7` the sorted speeds, `Hit 9 u` the N7K4 target
(a time in the first two rounds with all eight points in `K(1/9)`).  K = 5 means `u 2 < 8 ≤ u 3`; the slabs are
closed (`u 2 ≤ 8`, `lo ≤ u 3 ≤ hi`), exactly the zg region files `K5_PHASE/reg/s<lo>_<hi>.txt`.
-/

open CoveringAtInfinity

namespace Delta5.Plan.K5

open Delta5.N7K4 (Hit)

/-- the fast speeds (same definition as `Delta5.Plan.All.big`) -/
noncomputable def big (z : Fin 7 → ℝ) : Finset (Fin 7) :=
  Finset.univ.filter (fun i => 8 ≤ z i)

/-- the K = 5 target, the type of `Delta5.Plan.All.CaseKs 5` -/
def K5Target : Prop :=
  ∀ w : Fin 7 → ℝ, Monotone w → (∀ i, 1 ≤ w i) → (big w).card = 5 → Covered 2 (delta 7) w

/-- a closed slab `lo ≤ z_3 ≤ hi` of K = 5 (paper indices: `u 3 = z_3`) -/
def K5Slab (lo hi : ℕ) : Prop :=
  ∀ u : ℕ → ℝ, u 0 = 1 → 1 ≤ u 1 → u 1 ≤ u 2 → u 2 ≤ u 3 → u 3 ≤ u 4 → u 4 ≤ u 5 → u 5 ≤ u 6 → u 6 ≤ u 7 →
    u 2 ≤ 8 → (lo : ℝ) ≤ u 3 → u 3 ≤ (hi : ℝ) → Hit 9 u

/-- the unbounded slab `z_3 ≥ lo` -/
def K5SlabInf (lo : ℕ) : Prop :=
  ∀ u : ℕ → ℝ, u 0 = 1 → 1 ≤ u 1 → u 1 ≤ u 2 → u 2 ≤ u 3 → u 3 ≤ u 4 → u 4 ≤ u 5 → u 5 ≤ u 6 → u 6 ≤ u 7 →
    u 2 ≤ 8 → (lo : ℝ) ≤ u 3 → Hit 9 u

/-- the slab cut points used by the K = 5 certificates -/
def slabPairs : List (ℕ × ℕ) :=
  [(8, 9), (9, 10), (10, 11), (11, 12), (12, 13), (13, 14), (14, 15), (15, 16), (16, 32)]

def AllSlabs5 : Prop := (∀ p ∈ slabPairs, K5Slab p.1 p.2) ∧ K5SlabInf 32

/-! ## the zg region list of a slab, and the parametric bridge from a packed box theorem -/

/-- `c i j p q` of a zg region file is `(i, j, p, q)`: `z i * q ≤ p * z j`.  This is `K5_PHASE/reg/s9_10.txt` with
`9, 10` replaced by `lo, hi`. -/
def slabCons (lo hi : ℕ) : List (ℕ × ℕ × ℕ × ℕ) :=
  [(0, 1, 1, 1), (1, 2, 1, 1), (2, 3, 1, 1), (3, 4, 1, 1), (4, 5, 1, 1), (5, 6, 1, 1), (6, 7, 1, 1),
   (2, 0, 8, 1), (0, 3, 1, lo), (3, 0, hi, 1)]

/-- the conclusion of `Packed.box_hit` for a region list -/
def BoxStmt (cs : List (ℕ × ℕ × ℕ × ℕ)) : Prop :=
  ∀ z : ℕ → ℝ, z 0 = 1 → (∀ k, k ≤ 7 → 0 < z k) → Delta5.Packed.ConsP z cs → Hit 9 z

/-- PROVED: every zg slab is one application of this lemma to its box theorem. -/
theorem slab_of_box (lo hi : ℕ) (h : BoxStmt (slabCons lo hi)) : K5Slab lo hi := by
  intro u h0 h1 h12 h23 h34 h45 h56 h67 h2 hlo hhi
  have hpos : ∀ k, k ≤ 7 → 0 < u k := by
    intro k hk
    interval_cases k <;> linarith
  refine h u h0 hpos ?_
  intro c hc
  simp only [slabCons, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [h0, Nat.cast_one, Nat.cast_ofNat, mul_one, one_mul] <;> linarith

/-! ## K = 5 for sorted speeds -/

theorem k5_split (w : Fin 7 → ℝ) (hw : Monotone w) (hk : (big w).card = 5) : w 1 < 8 ∧ 8 ≤ w 2 := by
  constructor
  · by_contra hc
    push Not at hc
    have hsub : (Finset.univ.filter (fun i : Fin 7 => (1 : Fin 7) ≤ i)) ⊆ big w := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      simp only [big, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hc.trans (hw hi)
    have := Finset.card_le_card hsub
    rw [hk] at this
    revert this; decide
  · by_contra hc
    push Not at hc
    have hsub : big w ⊆ Finset.univ.filter (fun i : Fin 7 => (3 : Fin 7) ≤ i) := by
      intro i hi
      simp only [big, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_contra hlt
      push Not at hlt
      have : i ≤ 2 := by omega
      have := hw this
      linarith
    have := Finset.card_le_card hsub
    rw [hk] at this
    revert this; decide

theorem pick_slab (x : ℝ) (h8 : 8 ≤ x) (h32 : x ≤ 32) : ∃ p ∈ slabPairs, (p.1 : ℝ) ≤ x ∧ x ≤ p.2 := by
  by_cases a0 : x ≤ 9
  · exact ⟨(8, 9), by simp [slabPairs], by norm_num; linarith, by norm_num; linarith⟩
  by_cases a1 : x ≤ 10
  · exact ⟨(9, 10), by simp [slabPairs], by norm_num; linarith, by norm_num; linarith⟩
  by_cases a2 : x ≤ 11
  · exact ⟨(10, 11), by simp [slabPairs], by norm_num; linarith, by norm_num; linarith⟩
  by_cases a3 : x ≤ 12
  · exact ⟨(11, 12), by simp [slabPairs], by norm_num; linarith, by norm_num; linarith⟩
  by_cases a4 : x ≤ 13
  · exact ⟨(12, 13), by simp [slabPairs], by norm_num; linarith, by norm_num; linarith⟩
  by_cases a5 : x ≤ 14
  · exact ⟨(13, 14), by simp [slabPairs], by norm_num; linarith, by norm_num; linarith⟩
  by_cases a6 : x ≤ 15
  · exact ⟨(14, 15), by simp [slabPairs], by norm_num; linarith, by norm_num; linarith⟩
  by_cases a7 : x ≤ 16
  · exact ⟨(15, 16), by simp [slabPairs], by norm_num; linarith, by norm_num; linarith⟩
  · exact ⟨(16, 32), by simp [slabPairs], by norm_num; linarith, by norm_num; linarith⟩

/-- PROVED: the K = 5 target from the nine slab statements. -/
theorem K5_of_slabs (hS : AllSlabs5) : K5Target := by
  intro w hw hz hk
  obtain ⟨hw1, hw2⟩ := k5_split w hw hk
  let u : ℕ → ℝ := fun k => if k = 0 then 1 else if h : k - 1 < 7 then w ⟨k - 1, h⟩ else 0
  have hu : ∀ i : Fin 7, u (i.1 + 1) = w i := by intro i; simp [u]
  have e1 : u 1 = w 0 := hu 0
  have e2 : u 2 = w 1 := hu 1
  have e3 : u 3 = w 2 := hu 2
  have e4 : u 4 = w 3 := hu 3
  have e5 : u 5 = w 4 := hu 4
  have e6 : u 6 = w 5 := hu 5
  have e7 : u 7 = w 6 := hu 6
  have m : ∀ a b : Fin 7, a ≤ b → w a ≤ w b := fun a b h => hw h
  have h0 : u 0 = 1 := by simp [u]
  have c1 : 1 ≤ u 1 := by rw [e1]; exact hz 0
  have c12 : u 1 ≤ u 2 := by rw [e1, e2]; exact m 0 1 (by decide)
  have c23 : u 2 ≤ u 3 := by rw [e2, e3]; exact m 1 2 (by decide)
  have c34 : u 3 ≤ u 4 := by rw [e3, e4]; exact m 2 3 (by decide)
  have c45 : u 4 ≤ u 5 := by rw [e4, e5]; exact m 3 4 (by decide)
  have c56 : u 5 ≤ u 6 := by rw [e5, e6]; exact m 4 5 (by decide)
  have c67 : u 6 ≤ u 7 := by rw [e6, e7]; exact m 5 6 (by decide)
  have c2 : u 2 ≤ 8 := by rw [e2]; exact hw1.le
  have hHit : Hit 9 u := by
    by_cases hbig : u 3 ≤ 32
    · obtain ⟨p, hp, hp1, hp2⟩ := pick_slab (u 3) (by rw [e3]; exact hw2) hbig
      exact hS.1 p hp u h0 c1 c12 c23 c34 c45 c56 c67 c2 hp1 hp2
    · push Not at hbig
      exact hS.2 u h0 c1 c12 c23 c34 c45 c56 c67 c2 (by push_cast; linarith)
  obtain ⟨t, ht, hi⟩ := hHit
  unfold Covered
  rw [Delta5.N7K4.delta_seven']
  refine ⟨t, ht, fun i => ?_⟩
  have := hi (i.1 + 1) (by omega)
  rw [hu i] at this
  exact this

end Delta5.Plan.K5
