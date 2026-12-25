import LRSpectrumFull.Delta5.N7K4.Walk

/-!
# N7K4.Assemble: the `K ≤ 4` statement from the piece-wise hit theorems

`K4_of_slices` : if the certified region `z_4 ≤ 8` (`Kle3`) and the 24 slices of `z_4 ∈ [8, ∞)` hold as
`Hit 9` statements (each is a theorem produced by `gen_slice`: a module of kernel-checked pieces), then every
`z : Fin 7 → ℝ` with `z i ≥ 1` and at most four entries `≥ 8` satisfies `Covered 2 (delta 7) z`.
-/

open CoveringAtInfinity

namespace Delta5.N7K4

/-- the hypotheses of a generated slice theorem, `lo ≤ z_4 ≤ hi` -/
def SliceHyp (lo hi : ℕ) : Prop :=
  ∀ z : ℕ → ℝ, z 0 = 1 → 1 ≤ z 1 → z 1 ≤ z 2 → z 2 ≤ z 3 → z 3 ≤ z 4 → z 4 ≤ z 5 → z 5 ≤ z 6 → z 6 ≤ z 7 →
    z 3 ≤ 8 → z 0 * (lo : ℝ) ≤ 1 * z 4 → z 4 * 1 ≤ (hi : ℝ) * z 0 → Hit 9 z

def SliceInf (lo : ℕ) : Prop :=
  ∀ z : ℕ → ℝ, z 0 = 1 → 1 ≤ z 1 → z 1 ≤ z 2 → z 2 ≤ z 3 → z 3 ≤ z 4 → z 4 ≤ z 5 → z 5 ≤ z 6 → z 6 ≤ z 7 →
    z 3 ≤ 8 → z 0 * (lo : ℝ) ≤ 1 * z 4 → Hit 9 z

def Kle3 : Prop :=
  ∀ z : ℕ → ℝ, z 0 = 1 → 1 ≤ z 1 → z 1 ≤ z 2 → z 2 ≤ z 3 → z 3 ≤ z 4 → z 4 ≤ z 5 → z 5 ≤ z 6 → z 6 ≤ z 7 →
    z 3 ≤ 8 → z 4 * 1 ≤ (8 : ℝ) * z 0 → Hit 9 z

def slicePairs : List (ℕ × ℕ) := [(8, 9), (9, 10), (10, 11), (11, 12), (12, 13), (13, 14), (14, 15), (15, 16), (16, 20), (20, 24), (24, 28), (28, 32), (32, 36), (36, 40), (40, 44), (44, 48), (48, 52), (52, 56), (56, 60), (60, 64), (64, 96), (96, 128), (128, 256)]

def AllSlices : Prop := (∀ p ∈ slicePairs, SliceHyp p.1 p.2) ∧ SliceInf 256

theorem mem_pair {x : ℝ} {lo hi : ℕ} (h1 : (lo : ℝ) ≤ x) (h2 : x ≤ hi) (hm : (lo, hi) ∈ slicePairs) :
    ∃ p ∈ slicePairs, (p.1 : ℝ) ≤ x ∧ x ≤ p.2 := ⟨(lo, hi), hm, h1, h2⟩

theorem cover_slices (x : ℝ) (hx8 : 8 ≤ x) (hx256 : x < 256) : ∃ p ∈ slicePairs, (p.1 : ℝ) ≤ x ∧ x ≤ p.2 := by
  by_cases a0 : x ≤ 9
  · exact mem_pair (lo := 8) (hi := 9) (by norm_num; linarith) a0 (by simp [slicePairs])
  by_cases a1 : x ≤ 10
  · exact mem_pair (lo := 9) (hi := 10) (by norm_num; linarith) a1 (by simp [slicePairs])
  by_cases a2 : x ≤ 11
  · exact mem_pair (lo := 10) (hi := 11) (by norm_num; linarith) a2 (by simp [slicePairs])
  by_cases a3 : x ≤ 12
  · exact mem_pair (lo := 11) (hi := 12) (by norm_num; linarith) a3 (by simp [slicePairs])
  by_cases a4 : x ≤ 13
  · exact mem_pair (lo := 12) (hi := 13) (by norm_num; linarith) a4 (by simp [slicePairs])
  by_cases a5 : x ≤ 14
  · exact mem_pair (lo := 13) (hi := 14) (by norm_num; linarith) a5 (by simp [slicePairs])
  by_cases a6 : x ≤ 15
  · exact mem_pair (lo := 14) (hi := 15) (by norm_num; linarith) a6 (by simp [slicePairs])
  by_cases a7 : x ≤ 16
  · exact mem_pair (lo := 15) (hi := 16) (by norm_num; linarith) a7 (by simp [slicePairs])
  by_cases a8 : x ≤ 20
  · exact mem_pair (lo := 16) (hi := 20) (by norm_num; linarith) a8 (by simp [slicePairs])
  by_cases a9 : x ≤ 24
  · exact mem_pair (lo := 20) (hi := 24) (by norm_num; linarith) a9 (by simp [slicePairs])
  by_cases a10 : x ≤ 28
  · exact mem_pair (lo := 24) (hi := 28) (by norm_num; linarith) a10 (by simp [slicePairs])
  by_cases a11 : x ≤ 32
  · exact mem_pair (lo := 28) (hi := 32) (by norm_num; linarith) a11 (by simp [slicePairs])
  by_cases a12 : x ≤ 36
  · exact mem_pair (lo := 32) (hi := 36) (by norm_num; linarith) a12 (by simp [slicePairs])
  by_cases a13 : x ≤ 40
  · exact mem_pair (lo := 36) (hi := 40) (by norm_num; linarith) a13 (by simp [slicePairs])
  by_cases a14 : x ≤ 44
  · exact mem_pair (lo := 40) (hi := 44) (by norm_num; linarith) a14 (by simp [slicePairs])
  by_cases a15 : x ≤ 48
  · exact mem_pair (lo := 44) (hi := 48) (by norm_num; linarith) a15 (by simp [slicePairs])
  by_cases a16 : x ≤ 52
  · exact mem_pair (lo := 48) (hi := 52) (by norm_num; linarith) a16 (by simp [slicePairs])
  by_cases a17 : x ≤ 56
  · exact mem_pair (lo := 52) (hi := 56) (by norm_num; linarith) a17 (by simp [slicePairs])
  by_cases a18 : x ≤ 60
  · exact mem_pair (lo := 56) (hi := 60) (by norm_num; linarith) a18 (by simp [slicePairs])
  by_cases a19 : x ≤ 64
  · exact mem_pair (lo := 60) (hi := 64) (by norm_num; linarith) a19 (by simp [slicePairs])
  by_cases a20 : x ≤ 96
  · exact mem_pair (lo := 64) (hi := 96) (by norm_num; linarith) a20 (by simp [slicePairs])
  by_cases a21 : x ≤ 128
  · exact mem_pair (lo := 96) (hi := 128) (by norm_num; linarith) a21 (by simp [slicePairs])
  by_cases a22 : x ≤ 256
  · exact mem_pair (lo := 128) (hi := 256) (by norm_num; linarith) a22 (by simp [slicePairs])
  exact absurd hx256 (by linarith)

theorem covered_of_perm' {d : ℕ} (σ : Equiv.Perm (Fin d)) (z : Fin d → ℝ) {N : ℕ} {δ : ℝ}
    (h : Covered N δ (z ∘ σ)) : Covered N δ z := by
  obtain ⟨t, ht, hi⟩ := h
  refine ⟨t, ht, fun j => ?_⟩
  have := hi (σ.symm j)
  simpa using this

theorem delta_seven' : delta 7 = 1 / 9 := by unfold delta; norm_num

theorem hit_of_sorted (hK : Kle3) (hS : AllSlices) (u : ℕ → ℝ) (hz0 : u 0 = 1) (h0 : 1 ≤ u 1)
    (h1 : u 1 ≤ u 2) (h2 : u 2 ≤ u 3) (h3 : u 3 ≤ u 4) (h4 : u 4 ≤ u 5) (h5 : u 5 ≤ u 6) (h6 : u 6 ≤ u 7)
    (h8 : u 3 ≤ 8) : Hit 9 u := by
  by_cases hle : u 4 ≤ 8
  · exact hK u hz0 h0 h1 h2 h3 h4 h5 h6 h8 (by rw [hz0]; linarith)
  · rw [not_le] at hle
    by_cases hbig : u 4 < 256
    · obtain ⟨p, hp, hp1, hp2⟩ := cover_slices (u 4) hle.le hbig
      exact hS.1 p hp u hz0 h0 h1 h2 h3 h4 h5 h6 h8 (by rw [hz0]; linarith) (by rw [hz0]; linarith)
    · rw [not_lt] at hbig
      exact hS.2 u hz0 h0 h1 h2 h3 h4 h5 h6 h8 (by rw [hz0]; push_cast; linarith)

theorem K4_of_slices (hK : Kle3) (hS : AllSlices) (z : Fin 7 → ℝ) (hz : ∀ i, 1 ≤ z i)
    (hfour : ∀ S : Finset (Fin 7), 5 ≤ S.card → ∃ i ∈ S, z i < 8) : Covered 2 (delta 7) z := by
  have hmono := Tuple.monotone_sort z
  set σ := Tuple.sort z with hσ
  set w : Fin 7 → ℝ := z ∘ σ with hw
  have hw2 : w 2 < 8 := by
    by_contra hcon
    rw [not_lt] at hcon
    obtain ⟨i, hi, hlt⟩ := hfour (Finset.image σ (Finset.Icc 2 6)) (by
      rw [Finset.card_image_of_injective _ σ.injective]; decide)
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hi
    have hj2 : (2 : Fin 7) ≤ j := (Finset.mem_Icc.1 hj).1
    have : w 2 ≤ w j := hmono hj2
    simp only [hw, Function.comp] at this hcon
    linarith
  let u : ℕ → ℝ := fun k => if k = 0 then 1 else if h : k - 1 < 7 then w ⟨k - 1, h⟩ else 0
  have hu : ∀ i : Fin 7, u (i.1 + 1) = w i := by
    intro i
    simp [u]
  have hmono' : ∀ a b : Fin 7, a ≤ b → w a ≤ w b := fun a b h => hmono h
  have hHit := hit_of_sorted hK hS u (by simp [u]) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · obtain ⟨t, ht, hi⟩ := hHit
    refine covered_of_perm' σ z ?_
    unfold Covered
    rw [delta_seven']
    refine ⟨t, ht, fun i => ?_⟩
    have := hi (i.1 + 1) (by omega)
    rw [hu i] at this
    exact this
  · have a : u 1 = w 0 := hu ⟨0, by norm_num⟩
    rw [a]; exact hz _
  · have a : u 1 = w 0 := hu ⟨0, by norm_num⟩
    have b : u 2 = w 1 := hu ⟨1, by norm_num⟩
    rw [a, b]; exact hmono' 0 1 (by decide)
  · have a : u 2 = w 1 := hu ⟨1, by norm_num⟩
    have b : u 3 = w 2 := hu ⟨2, by norm_num⟩
    rw [a, b]; exact hmono' 1 2 (by decide)
  · have a : u 3 = w 2 := hu ⟨2, by norm_num⟩
    have b : u 4 = w 3 := hu ⟨3, by norm_num⟩
    rw [a, b]; exact hmono' 2 3 (by decide)
  · have a : u 4 = w 3 := hu ⟨3, by norm_num⟩
    have b : u 5 = w 4 := hu ⟨4, by norm_num⟩
    rw [a, b]; exact hmono' 3 4 (by decide)
  · have a : u 5 = w 4 := hu ⟨4, by norm_num⟩
    have b : u 6 = w 5 := hu ⟨5, by norm_num⟩
    rw [a, b]; exact hmono' 4 5 (by decide)
  · have a : u 6 = w 5 := hu ⟨5, by norm_num⟩
    have b : u 7 = w 6 := hu ⟨6, by norm_num⟩
    rw [a, b]; exact hmono' 5 6 (by decide)
  · have a : u 3 = w 2 := hu ⟨2, by norm_num⟩
    rw [a]; exact hw2.le

end Delta5.N7K4
