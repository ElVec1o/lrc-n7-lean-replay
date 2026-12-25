import LRSpectrumFull.Delta5.WorstTime.LoadP

/-! PHI(6, 3, 4) configuration: level 1/6, three fast runners, multipliers `j ≤ 4`, scale `M = 2^40`;
side conditions: sorted, `ρ_3 ≤ 5 ρ_2`, `1/ρ_1 + 2/ρ_2 + 4/ρ_3 > 2`; root box `ρ ∈ [1, (5/2, 4, 20)]`, `X ∈ [0,1]`. -/

namespace Delta5.WorstTime.Ph4
open Phase

def cfg : PCfgH :=
  { c := { D := 6, NF := 3, J := 4, M := 1099511627776 }, cap := 5, w1 := 1, w2 := 2, w3 := 4, W := 2 }

def lo : List ℕ := [1099511627776, 1099511627776, 1099511627776, 0, 0, 0]

def hi : List ℕ := [2748779069440, 4398046511104, 21990232555520, 1099511627776, 1099511627776, 1099511627776]

end Delta5.WorstTime.Ph4
