import LRSpectrumFull.Delta5.K5.Final.Slabs
import LRSpectrumFull.Delta5.K5.Final.Tiles16
import LRSpectrumFull.Delta5.K5.Final.Tiles32
import LRSpectrumFull.Delta5.K5.Final.PinsGlue
import LRSpectrumFull.Delta5.K5.Data.PF16Asm
import LRSpectrumFull.Delta5.K5.Data.PF32Asm

/-!
# K5.Final.All: `HypK5` (= `AllSlabs5`) and `CaseKs 5` from the exact certificates (generated glue; WRITTEN, NOT COMPILED)

The ONLY remaining hypothesis is `hL`: the St(5) lines of `usedLines` (each a `replay-st5` theorem, see `PinsLink` for link mode).
-/

namespace Delta5.K5.Final
open Delta5.Plan.K5

theorem hK5_of_lines (hL : ∀ l ∈ usedLines, StD 9 4 l) : AllSlabs5 :=
  K5_all_slabs hz_all h89_all (PF16.Asm.slab1632 (pins16_of_lines hL) tiles16_ok)
    (PF32.slabInf32_chunked (pins32_of_lines hL) tiles32_ok)

theorem caseKs5_of_lines (hL : ∀ l ∈ usedLines, StD 9 4 l) : Delta5.Plan.All.CaseKs 5 :=
  K5_of_slabs (hK5_of_lines hL)

end Delta5.K5.Final

#print axioms Delta5.K5.Final.hK5_of_lines
#print axioms Delta5.K5.Final.caseKs5_of_lines
