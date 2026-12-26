import LRSpectrumFull.Delta5.N7K4.Inst
import LRSpectrumFull.Delta5.N7K4S.FS.s008_9
import LRSpectrumFull.Delta5.N7K4S.FS.s009_10
import LRSpectrumFull.Delta5.N7K4S.FS.s010_11
import LRSpectrumFull.Delta5.N7K4S.FS.s011_12
import LRSpectrumFull.Delta5.N7K4S.FS.s012_13
import LRSpectrumFull.Delta5.N7K4S.FS.s013_14
import LRSpectrumFull.Delta5.N7K4S.FS.s014_15
import LRSpectrumFull.Delta5.N7K4S.FS.s015_16
import LRSpectrumFull.Delta5.N7K4S.FS.s016_20
import LRSpectrumFull.Delta5.N7K4S.FS.s020_24
import LRSpectrumFull.Delta5.N7K4S.FS.s024_28
import LRSpectrumFull.Delta5.N7K4S.FS.s028_32
import LRSpectrumFull.Delta5.N7K4S.FS.s032_36
import LRSpectrumFull.Delta5.N7K4S.FS.s036_40
import LRSpectrumFull.Delta5.N7K4.ck.s040_44_0003
import LRSpectrumFull.Delta5.N7K4S.FS.s044_48
import LRSpectrumFull.Delta5.N7K4S.FS.s048_52
import LRSpectrumFull.Delta5.N7K4S.FS.s052_56
import LRSpectrumFull.Delta5.N7K4S.FS.s056_60
import LRSpectrumFull.Delta5.N7K4S.FS.s060_64
import LRSpectrumFull.Delta5.N7K4S.FS.s064_96
import LRSpectrumFull.Delta5.N7K4.ck.s096_128_0001
import LRSpectrumFull.Delta5.N7K4S.FS.kle3

/-!
# N7K4S.FinalS: the `K ≤ 4` part of `riffordN 7 ≤ 2`, assembled from the slice theorems

`Kle3` (the region z_4 ≤ 8) and the 24 slices of z_4 ≥ 8, each a `Hit 9` theorem whose proof is a tree of kernel-checked
pieces (L leaves: `N7K4.Fast`; counted leaves C: `N7K4S.CCore`), are assembled by `K4_of_slices`.
-/

open CoveringAtInfinity

namespace Delta5.N7K4

theorem kle3_proof : Kle3 := by
  intro z h0 h1 h2 h3 h4 h5 h6 h7 h8 hx
  exact hit_Skle3 z h0 h1 h2 h3 h4 h5 h6 h7 h8 (by simpa using hx)

theorem sl_8_9 : SliceHyp 8 9 := by
  intro z h0 h1 h2 h3 h4 h5 h6 h7 h8 hx hy
  exact hit_Ss008_9 z h0 h1 h2 h3 h4 h5 h6 h7 h8 (by simpa using hx) (by simpa using hy)

theorem sl_9_10 : SliceHyp 9 10 := by
  intro z h0 h1 h2 h3 h4 h5 h6 h7 h8 hx hy
  exact hit_Ss009_10 z h0 h1 h2 h3 h4 h5 h6 h7 h8 (by simpa using hx) (by simpa using hy)

theorem sl_10_11 : SliceHyp 10 11 := by
  intro z h0 h1 h2 h3 h4 h5 h6 h7 h8 hx hy
  exact hit_Ss010_11 z h0 h1 h2 h3 h4 h5 h6 h7 h8 (by simpa using hx) (by simpa using hy)

theorem sl_11_12 : SliceHyp 11 12 := by
  intro z h0 h1 h2 h3 h4 h5 h6 h7 h8 hx hy
  exact hit_Ss011_12 z h0 h1 h2 h3 h4 h5 h6 h7 h8 (by simpa using hx) (by simpa using hy)

theorem sl_12_13 : SliceHyp 12 13 := by
  intro z h0 h1 h2 h3 h4 h5 h6 h7 h8 hx hy
  exact hit_Ss012_13 z h0 h1 h2 h3 h4 h5 h6 h7 h8 (by simpa using hx) (by simpa using hy)

theorem sl_13_14 : SliceHyp 13 14 := by
  intro z h0 h1 h2 h3 h4 h5 h6 h7 h8 hx hy
  exact hit_Ss013_14 z h0 h1 h2 h3 h4 h5 h6 h7 h8 (by simpa using hx) (by simpa using hy)

theorem sl_14_15 : SliceHyp 14 15 := by
  intro z h0 h1 h2 h3 h4 h5 h6 h7 h8 hx hy
  exact hit_Ss014_15 z h0 h1 h2 h3 h4 h5 h6 h7 h8 (by simpa using hx) (by simpa using hy)

theorem sl_15_16 : SliceHyp 15 16 := by
  intro z h0 h1 h2 h3 h4 h5 h6 h7 h8 hx hy
  exact hit_Ss015_16 z h0 h1 h2 h3 h4 h5 h6 h7 h8 (by simpa using hx) (by simpa using hy)

theorem sl_16_20 : SliceHyp 16 20 := by
  intro z h0 h1 h2 h3 h4 h5 h6 h7 h8 hx hy
  exact hit_Ss016_20 z h0 h1 h2 h3 h4 h5 h6 h7 h8 (by simpa using hx) (by simpa using hy)

theorem sl_20_24 : SliceHyp 20 24 := by
  intro z h0 h1 h2 h3 h4 h5 h6 h7 h8 hx hy
  exact hit_Ss020_24 z h0 h1 h2 h3 h4 h5 h6 h7 h8 (by simpa using hx) (by simpa using hy)

theorem sl_24_28 : SliceHyp 24 28 := by
  intro z h0 h1 h2 h3 h4 h5 h6 h7 h8 hx hy
  exact hit_Ss024_28 z h0 h1 h2 h3 h4 h5 h6 h7 h8 (by simpa using hx) (by simpa using hy)

theorem sl_28_32 : SliceHyp 28 32 := by
  intro z h0 h1 h2 h3 h4 h5 h6 h7 h8 hx hy
  exact hit_Ss028_32 z h0 h1 h2 h3 h4 h5 h6 h7 h8 (by simpa using hx) (by simpa using hy)

theorem sl_32_36 : SliceHyp 32 36 := by
  intro z h0 h1 h2 h3 h4 h5 h6 h7 h8 hx hy
  exact hit_Ss032_36 z h0 h1 h2 h3 h4 h5 h6 h7 h8 (by simpa using hx) (by simpa using hy)

theorem sl_36_40 : SliceHyp 36 40 := by
  intro z h0 h1 h2 h3 h4 h5 h6 h7 h8 hx hy
  exact hit_Ss036_40 z h0 h1 h2 h3 h4 h5 h6 h7 h8 (by simpa using hx) (by simpa using hy)

theorem sl_40_44 : SliceHyp 40 44 := by
  intro z h0 h1 h2 h3 h4 h5 h6 h7 h8 hx hy
  exact hit_Ss040_44 z h0 h1 h2 h3 h4 h5 h6 h7 h8 (by simpa using hx) (by simpa using hy)

theorem sl_44_48 : SliceHyp 44 48 := by
  intro z h0 h1 h2 h3 h4 h5 h6 h7 h8 hx hy
  exact hit_Ss044_48 z h0 h1 h2 h3 h4 h5 h6 h7 h8 (by simpa using hx) (by simpa using hy)

theorem sl_48_52 : SliceHyp 48 52 := by
  intro z h0 h1 h2 h3 h4 h5 h6 h7 h8 hx hy
  exact hit_Ss048_52 z h0 h1 h2 h3 h4 h5 h6 h7 h8 (by simpa using hx) (by simpa using hy)

theorem sl_52_56 : SliceHyp 52 56 := by
  intro z h0 h1 h2 h3 h4 h5 h6 h7 h8 hx hy
  exact hit_Ss052_56 z h0 h1 h2 h3 h4 h5 h6 h7 h8 (by simpa using hx) (by simpa using hy)

theorem sl_56_60 : SliceHyp 56 60 := by
  intro z h0 h1 h2 h3 h4 h5 h6 h7 h8 hx hy
  exact hit_Ss056_60 z h0 h1 h2 h3 h4 h5 h6 h7 h8 (by simpa using hx) (by simpa using hy)

theorem sl_60_64 : SliceHyp 60 64 := by
  intro z h0 h1 h2 h3 h4 h5 h6 h7 h8 hx hy
  exact hit_Ss060_64 z h0 h1 h2 h3 h4 h5 h6 h7 h8 (by simpa using hx) (by simpa using hy)

theorem sl_64_96 : SliceHyp 64 96 := by
  intro z h0 h1 h2 h3 h4 h5 h6 h7 h8 hx hy
  exact hit_Ss064_96 z h0 h1 h2 h3 h4 h5 h6 h7 h8 (by simpa using hx) (by simpa using hy)

theorem sl_96_128 : SliceHyp 96 128 := by
  intro z h0 h1 h2 h3 h4 h5 h6 h7 h8 hx hy
  exact hit_Ss096_128 z h0 h1 h2 h3 h4 h5 h6 h7 h8 (by simpa using hx) (by simpa using hy)

theorem allSlices_proof : AllSlices := by
  refine ⟨fun p hp => ?_, sliceInf_256⟩
  simp only [slicePairs, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | exact slice_128_256 | exact sl_8_9 | exact sl_9_10 | exact sl_10_11 | exact sl_11_12 | exact sl_12_13 | exact sl_13_14 | exact sl_14_15 | exact sl_15_16 | exact sl_16_20 | exact sl_20_24 | exact sl_24_28 | exact sl_28_32 | exact sl_32_36 | exact sl_36_40 | exact sl_40_44 | exact sl_44_48 | exact sl_48_52 | exact sl_52_56 | exact sl_56_60 | exact sl_60_64 | exact sl_64_96 | exact sl_96_128

theorem K4_final (z : Fin 7 → ℝ) (hz : ∀ i, 1 ≤ z i)
    (hfour : ∀ S : Finset (Fin 7), 5 ≤ S.card → ∃ i ∈ S, z i < 8) : Covered 2 (delta 7) z :=
  K4_of_slices kle3_proof allSlices_proof z hz hfour

end Delta5.N7K4

#print axioms Delta5.N7K4.kle3_proof
#print axioms Delta5.N7K4.allSlices_proof
#print axioms Delta5.N7K4.K4_final
