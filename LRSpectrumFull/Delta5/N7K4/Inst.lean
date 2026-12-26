import LRSpectrumFull.Delta5.N7K4.Assemble
import LRSpectrumFull.Delta5.N7K4.Ss256_inf
import LRSpectrumFull.Delta5.N7K4.Ss128_256

/-!
# N7K4.Inst: the two completed slices as instances of the assembly hypotheses
-/

namespace Delta5.N7K4

theorem sliceInf_256 : SliceInf 256 := by
  intro z h0 h1 h2 h3 h4 h5 h6 h7 h8 hx
  exact hit_Ss256_inf z h0 h1 h2 h3 h4 h5 h6 h7 h8 (by simpa using hx)

theorem slice_128_256 : SliceHyp 128 256 := by
  intro z h0 h1 h2 h3 h4 h5 h6 h7 h8 hx hy
  exact hit_Ss128_256 z h0 h1 h2 h3 h4 h5 h6 h7 h8 (by simpa using hx) (by simpa using hy)

end Delta5.N7K4

#print axioms Delta5.N7K4.sliceInf_256
#print axioms Delta5.N7K4.slice_128_256
#print axioms Delta5.N7K4.K4_of_slices
