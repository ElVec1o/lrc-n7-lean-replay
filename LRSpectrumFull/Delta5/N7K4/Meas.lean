import LRSpectrumFull.Delta5.N7K4.Nested

/-!
# N7K4.Meas: Lemma B (the measure bound for `r ≥ 2` runners)

`lemB`: if `2 r δ < 1` and `(b - a)(1 - 2 r δ) > 2δ(1-2δ) Σ 1/v_k`, the interval `[a,b]` contains a time good (level `δ`)
for all `r` speeds `v_k > 0`.
Proof: the bad set of a speed `v` in `Ioc a b` has Lebesgue measure `≤ 2δ (b-a) + 2δ(1-2δ)/v`
(unit blocks: `≤ 2δ`; a rest piece: `≤ min (y, 2δ)`), the union bound, and `volume (Ioc a b) = b - a`.
-/

open CoveringAtInfinity MeasureTheory Set

namespace Delta5.N7K4

def Bad (δ : ℝ) : Set ℝ := {x | nd x < δ}

theorem nd_add_int (x : ℝ) (k : ℤ) : nd (x + k) = nd x := by
  unfold nd
  rw [round_add_intCast]
  congr 1
  push_cast; ring

theorem bad_add_int (δ x : ℝ) (k : ℤ) : (x + k ∈ Bad δ) ↔ x ∈ Bad δ := by
  simp only [Bad, mem_setOf_eq, nd_add_int]

theorem shift_eq (δ : ℝ) (k : ℤ) (S : Set ℝ) :
    volume (Bad δ ∩ ((fun x => x + (k : ℝ)) ⁻¹' S)) = volume (Bad δ ∩ S) := by
  have : (fun x => x + (k : ℝ)) ⁻¹' (Bad δ ∩ S) = Bad δ ∩ ((fun x => x + (k : ℝ)) ⁻¹' S) := by
    ext x; simp only [mem_preimage, mem_inter_iff, bad_add_int]
  rw [← this]
  exact measure_preimage_add_right volume (k : ℝ) (Bad δ ∩ S)

theorem vol_unit0 {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : 2 * δ < 1) :
    volume (Bad δ ∩ Ioc (0 : ℝ) 1) ≤ ENNReal.ofReal (2 * δ) := by
  have hsub : Bad δ ∩ Ioc (0 : ℝ) 1 ⊆ Ioo 0 δ ∪ Ioc (1 - δ) 1 := by
    intro x ⟨hb, hx0, hx1⟩
    have hb' : |x - round x| < δ := hb
    have hr1 : (round x : ℝ) < x + δ := by have := abs_lt.mp hb'; linarith
    have hr2 : x - δ < (round x : ℝ) := by have := abs_lt.mp hb'; linarith
    have hr3 : (-1 : ℝ) < round x := by linarith
    have hr4 : (round x : ℝ) < 2 := by linarith
    have hr3' : (-1 : ℤ) < round x := by exact_mod_cast hr3
    have hr4' : round x < (2 : ℤ) := by exact_mod_cast hr4
    have : round x = 0 ∨ round x = 1 := by omega
    rcases this with h | h
    · left; rw [h] at hb'; simp at hb'; exact ⟨hx0, by rw [abs_of_pos hx0] at hb'; exact hb'⟩
    · right; rw [h] at hb'; simp at hb'
      refine ⟨?_, hx1⟩
      have := abs_lt.mp hb'; linarith
  calc volume (Bad δ ∩ Ioc (0 : ℝ) 1) ≤ volume (Ioo (0 : ℝ) δ ∪ Ioc (1 - δ) 1) := measure_mono hsub
    _ ≤ volume (Ioo (0 : ℝ) δ) + volume (Ioc (1 - δ) 1) := measure_union_le _ _
    _ = ENNReal.ofReal (δ - 0) + ENNReal.ofReal (1 - (1 - δ)) := by
        rw [Real.volume_Ioo, Real.volume_Ioc]
    _ = ENNReal.ofReal (2 * δ) := by
        rw [← ENNReal.ofReal_add (by linarith) (by linarith)]; congr 1; ring

theorem vol_unit {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : 2 * δ < 1) (c : ℝ) :
    volume (Bad δ ∩ Ioc c (c + 1)) ≤ ENNReal.ofReal (2 * δ) := by
  set k : ℤ := ⌊c⌋ with hk
  have hk1 : (k : ℝ) ≤ c := Int.floor_le c
  have hk2 : c < (k : ℝ) + 1 := Int.lt_floor_add_one c
  -- the unit block at k
  have hblock : volume (Bad δ ∩ Ioc (k : ℝ) ((k : ℝ) + 1)) ≤ ENNReal.ofReal (2 * δ) := by
    have := shift_eq δ k (Ioc (k : ℝ) ((k : ℝ) + 1))
    rw [← this]
    have hs : (fun x => x + (k : ℝ)) ⁻¹' Ioc (k : ℝ) ((k : ℝ) + 1) = Ioc (0 : ℝ) 1 := by
      ext x; simp only [mem_preimage, mem_Ioc]; constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
    rw [hs]; exact vol_unit0 hδ0 hδ1
  -- split Ioc k (k+1) at c
  have hsplit := measure_inter_add_diff (μ := volume) (Bad δ ∩ Ioc (k : ℝ) ((k : ℝ) + 1)) (measurableSet_Iic (a := c))
  have e1 : Bad δ ∩ Ioc (k : ℝ) ((k : ℝ) + 1) ∩ Iic c = Bad δ ∩ Ioc (k : ℝ) c := by
    ext x; simp only [mem_inter_iff, mem_Ioc, mem_Iic]; constructor
    · rintro ⟨⟨hb, h1, h2⟩, h3⟩; exact ⟨hb, h1, h3⟩
    · rintro ⟨hb, h1, h3⟩; exact ⟨⟨hb, h1, by linarith⟩, h3⟩
  have e2 : (Bad δ ∩ Ioc (k : ℝ) ((k : ℝ) + 1)) \ Iic c = Bad δ ∩ Ioc c ((k : ℝ) + 1) := by
    ext x; simp only [mem_diff, mem_inter_iff, mem_Ioc, mem_Iic, not_le]; constructor
    · rintro ⟨⟨hb, h1, h2⟩, h3⟩; exact ⟨hb, h3, h2⟩
    · rintro ⟨hb, h3, h2⟩; exact ⟨⟨hb, by linarith, h2⟩, h3⟩
  rw [e1, e2] at hsplit
  -- shift the second part
  have hshift : volume (Bad δ ∩ Ioc (k : ℝ) c) = volume (Bad δ ∩ Ioc ((k : ℝ) + 1) (c + 1)) := by
    have := shift_eq δ 1 (Ioc ((k : ℝ) + 1) (c + 1))
    have hs : (fun x => x + ((1 : ℤ) : ℝ)) ⁻¹' Ioc ((k : ℝ) + 1) (c + 1) = Ioc (k : ℝ) c := by
      ext x; simp only [mem_preimage, mem_Ioc, Int.cast_one]; constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
    rw [hs] at this; exact this
  have hcov : Bad δ ∩ Ioc c (c + 1) ⊆ (Bad δ ∩ Ioc c ((k : ℝ) + 1)) ∪ (Bad δ ∩ Ioc ((k : ℝ) + 1) (c + 1)) := by
    intro x ⟨hb, h1, h2⟩
    rcases le_or_gt x ((k : ℝ) + 1) with h | h
    · left; exact ⟨hb, h1, h⟩
    · right; exact ⟨hb, h, h2⟩
  calc volume (Bad δ ∩ Ioc c (c + 1))
      ≤ volume ((Bad δ ∩ Ioc c ((k : ℝ) + 1)) ∪ (Bad δ ∩ Ioc ((k : ℝ) + 1) (c + 1))) := measure_mono hcov
    _ ≤ volume (Bad δ ∩ Ioc c ((k : ℝ) + 1)) + volume (Bad δ ∩ Ioc ((k : ℝ) + 1) (c + 1)) := measure_union_le _ _
    _ = volume (Bad δ ∩ Ioc c ((k : ℝ) + 1)) + volume (Bad δ ∩ Ioc (k : ℝ) c) := by rw [hshift]
    _ = volume (Bad δ ∩ Ioc (k : ℝ) c) + volume (Bad δ ∩ Ioc c ((k : ℝ) + 1)) := add_comm _ _
    _ = volume (Bad δ ∩ Ioc (k : ℝ) ((k : ℝ) + 1)) := hsplit
    _ ≤ _ := hblock

theorem vol_blocks {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : 2 * δ < 1) :
    ∀ (n : ℕ) (α y : ℝ), 0 ≤ y → y < 1 →
      volume (Bad δ ∩ Ioc α (α + n + y)) ≤ ENNReal.ofReal ((n : ℝ) * (2 * δ) + min y (2 * δ)) := by
  intro n
  induction n with
  | zero =>
    intro α y hy0 hy1
    simp only [Nat.cast_zero, add_zero, zero_mul, zero_add]
    rcases le_total y (2 * δ) with h | h
    · rw [min_eq_left h]
      calc volume (Bad δ ∩ Ioc α (α + y)) ≤ volume (Ioc α (α + y)) := measure_mono inter_subset_right
        _ = ENNReal.ofReal y := by rw [Real.volume_Ioc]; congr 1; ring
    · rw [min_eq_right h]
      calc volume (Bad δ ∩ Ioc α (α + y)) ≤ volume (Bad δ ∩ Ioc α (α + 1)) :=
            measure_mono (inter_subset_inter_right _ (Ioc_subset_Ioc_right (by linarith)))
        _ ≤ _ := vol_unit hδ0 hδ1 α
  | succ n ih =>
    intro α y hy0 hy1
    have hcov : Bad δ ∩ Ioc α (α + ((n + 1 : ℕ) : ℝ) + y) ⊆
        (Bad δ ∩ Ioc α (α + 1)) ∪ (Bad δ ∩ Ioc (α + 1) ((α + 1) + n + y)) := by
      intro x ⟨hb, h1, h2⟩
      rcases le_or_gt x (α + 1) with h | h
      · left; exact ⟨hb, h1, h⟩
      · right; refine ⟨hb, h, ?_⟩; push_cast at h2; linarith
    have hm : (0 : ℝ) ≤ min y (2 * δ) := le_min hy0 (by linarith)
    calc volume (Bad δ ∩ Ioc α (α + ((n + 1 : ℕ) : ℝ) + y))
        ≤ volume ((Bad δ ∩ Ioc α (α + 1)) ∪ (Bad δ ∩ Ioc (α + 1) ((α + 1) + n + y))) := measure_mono hcov
      _ ≤ volume (Bad δ ∩ Ioc α (α + 1)) + volume (Bad δ ∩ Ioc (α + 1) ((α + 1) + n + y)) := measure_union_le _ _
      _ ≤ ENNReal.ofReal (2 * δ) + ENNReal.ofReal ((n : ℝ) * (2 * δ) + min y (2 * δ)) :=
          add_le_add (vol_unit hδ0 hδ1 α) (ih (α + 1) y hy0 hy1)
      _ = ENNReal.ofReal (((n + 1 : ℕ) : ℝ) * (2 * δ) + min y (2 * δ)) := by
          rw [← ENNReal.ofReal_add (by linarith) (by positivity)]
          congr 1; push_cast; ring

/-- bad set of the speed `v` (time scale). -/
def BadT (δ v : ℝ) : Set ℝ := {t | nd (t * v) < δ}

theorem vol_badT {δ v : ℝ} (hδ0 : 0 < δ) (hδ1 : 2 * δ < 1) (hv : 0 < v) {a b : ℝ} (hab : a ≤ b) :
    volume (BadT δ v ∩ Ioc a b) ≤ ENNReal.ofReal (2 * δ * (b - a) + 2 * δ * (1 - 2 * δ) / v) := by
  have hpre : BadT δ v ∩ Ioc a b = (fun t => t * v) ⁻¹' (Bad δ ∩ Ioc (a * v) (b * v)) := by
    ext t
    simp only [BadT, Bad, mem_inter_iff, mem_setOf_eq, mem_preimage, mem_Ioc]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, mul_lt_mul_of_pos_right h2 hv, mul_le_mul_of_nonneg_right h3 hv.le⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, lt_of_mul_lt_mul_right h2 hv.le, le_of_mul_le_mul_right h3 hv⟩
  rw [hpre, Real.volume_preimage_mul_right hv.ne']
  set y : ℝ := b * v - a * v with hy
  have hy0 : 0 ≤ y := by rw [hy]; nlinarith
  set n : ℕ := ⌊y⌋₊ with hn
  have hn1 : (n : ℝ) ≤ y := Nat.floor_le hy0
  have hn2 : y < n + 1 := Nat.lt_floor_add_one y
  have hy1 : y - n < 1 := by linarith
  have hy2 : 0 ≤ y - n := by linarith
  have hblocks := vol_blocks hδ0 hδ1 n (a * v) (y - n) hy2 hy1
  have hsub : Bad δ ∩ Ioc (a * v) (b * v) = Bad δ ∩ Ioc (a * v) (a * v + n + (y - n)) := by
    congr 2; rw [hy]; ring
  rw [hsub]
  have hinv : |v⁻¹| = v⁻¹ := abs_of_pos (inv_pos.mpr hv)
  rw [hinv]
  calc ENNReal.ofReal v⁻¹ * volume (Bad δ ∩ Ioc (a * v) (a * v + n + (y - n)))
      ≤ ENNReal.ofReal v⁻¹ * ENNReal.ofReal ((n : ℝ) * (2 * δ) + min (y - n) (2 * δ)) :=
        mul_le_mul_left' hblocks _
    _ = ENNReal.ofReal (v⁻¹ * ((n : ℝ) * (2 * δ) + min (y - n) (2 * δ))) := by
        rw [ENNReal.ofReal_mul (inv_pos.mpr hv).le]
    _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        have key : (n : ℝ) * (2 * δ) + min (y - n) (2 * δ) ≤ 2 * δ * (b * v - a * v) + 2 * δ * (1 - 2 * δ) := by
          have hq : min (y - n) (2 * δ) - 2 * δ * (y - n) ≤ 2 * δ * (1 - 2 * δ) := by
            rcases le_total (y - n) (2 * δ) with h | h
            · rw [min_eq_left h]; nlinarith
            · rw [min_eq_right h]; nlinarith
          nlinarith
        have : v⁻¹ * ((n : ℝ) * (2 * δ) + min (y - n) (2 * δ)) ≤ v⁻¹ * (2 * δ * (b * v - a * v) + 2 * δ * (1 - 2 * δ)) :=
          mul_le_mul_of_nonneg_left key (inv_pos.mpr hv).le
        calc v⁻¹ * ((n : ℝ) * (2 * δ) + min (y - n) (2 * δ))
            ≤ v⁻¹ * (2 * δ * (b * v - a * v) + 2 * δ * (1 - 2 * δ)) := this
          _ = 2 * δ * (b - a) + 2 * δ * (1 - 2 * δ) / v := by field_simp

theorem lemB {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : 2 * δ < 1) (z : ℕ → ℝ) (k0 r : ℕ)
    (hz : ∀ k, k0 ≤ k → k < k0 + r → 0 < z k) (a b : ℝ) (hab : a ≤ b)
    (h : 2 * δ * (1 - 2 * δ) * sumInv z k0 r < (b - a) * (1 - 2 * (r : ℝ) * δ)) :
    ∃ t, a ≤ t ∧ t ≤ b ∧ ∀ k, k0 ≤ k → k < k0 + r → Gd δ (t * z k) := by
  by_contra hcon
  push Not at hcon
  have hcov : Ioc a b ⊆ ⋃ i ∈ Finset.range r, (BadT δ (z (k0 + i)) ∩ Ioc a b) := by
    intro t ht
    obtain ⟨k, hk1, hk2, hk3⟩ := hcon t ht.1.le ht.2
    simp only [mem_iUnion, Finset.mem_range]
    refine ⟨k - k0, by omega, ?_, ht⟩
    have : k0 + (k - k0) = k := by omega
    rw [this]
    show nd (t * z k) < δ
    exact not_le.mp hk3
  have h1 : ENNReal.ofReal (b - a) ≤ ∑ i ∈ Finset.range r, ENNReal.ofReal (2 * δ * (b - a) + 2 * δ * (1 - 2 * δ) / z (k0 + i)) := by
    calc ENNReal.ofReal (b - a) = volume (Ioc a b) := by rw [Real.volume_Ioc]
      _ ≤ volume (⋃ i ∈ Finset.range r, (BadT δ (z (k0 + i)) ∩ Ioc a b)) := measure_mono hcov
      _ ≤ ∑ i ∈ Finset.range r, volume (BadT δ (z (k0 + i)) ∩ Ioc a b) := measure_biUnion_finset_le _ _
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro i hi
        have hi' := Finset.mem_range.mp hi
        exact vol_badT hδ0 hδ1 (hz (k0 + i) (by omega) (by omega)) hab
  have hnn : ∀ i ∈ Finset.range r, 0 ≤ 2 * δ * (b - a) + 2 * δ * (1 - 2 * δ) / z (k0 + i) := by
    intro i hi
    have hi' := Finset.mem_range.mp hi
    have := hz (k0 + i) (by omega) (by omega)
    have : 0 < 1 - 2 * δ := by linarith
    have : 0 ≤ b - a := by linarith
    positivity
  rw [← ENNReal.ofReal_sum_of_nonneg hnn] at h1
  have hs : 0 ≤ ∑ i ∈ Finset.range r, (2 * δ * (b - a) + 2 * δ * (1 - 2 * δ) / z (k0 + i)) :=
    Finset.sum_nonneg hnn
  have h2 := (ENNReal.ofReal_le_ofReal_iff hs).mp h1
  have e : ∑ i ∈ Finset.range r, (2 * δ * (b - a) + 2 * δ * (1 - 2 * δ) / z (k0 + i)) =
      (r : ℝ) * (2 * δ * (b - a)) + 2 * δ * (1 - 2 * δ) * sumInv z k0 r := by
    rw [Finset.sum_add_distrib]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    unfold sumInv
    rw [Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [e] at h2
  nlinarith

end Delta5.N7K4
