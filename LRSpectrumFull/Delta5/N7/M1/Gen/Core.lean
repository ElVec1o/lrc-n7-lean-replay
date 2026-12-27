import Mathlib
import LRSpectrumFull.Delta5.N7.M1.M1D

/-!
# N7.M1.Gen.Core: glue for the generated chunk theorems (GEN_M23, 2026-12-27, Sonnet 5.5)

`GoodAll p G hs` is the hypothesis shape of `chunk_closed` (`hch`); `goodAll_nil`/`goodAll_cons` let a generated chunk theorem list its children by
name: `a_i hC := chunk_closed ... run_i (goodAll_cons (a_c1 hC) (goodAll_cons (a_c2 hC) goodAll_nil))`.  Nothing is assumed: the hole list
`hs` is fixed by the kernel-checked `run_i`.
-/

namespace Delta5.N7acc.M1.Gen
open Delta5.N7acc Delta5.N7acc.Q Delta5.N7acc.M1

/-- decode a token list packed by `m23gen` (per token: a 12-bit length, then that many bits, least significant first).  Soundness does not use any
property of this function: the kernel evaluates `runChunkH ... (unpackToks cnt N) ...`, so whatever list it denotes is the list that was checked. -/
def unpackToks : ℕ → ℕ → List ℕ
  | 0, _ => []
  | c + 1, N =>
    let len := N % 4096
    let N1 := N / 4096
    (N1 % 2 ^ len) :: unpackToks c (N1 / 2 ^ len)

abbrev GoodAll (p : Par) (G : (ℕ → ℝ) → Prop) (hs : List ℕ) : Prop := ∀ T ∈ hs, Good p G T

theorem goodAll_nil {p : Par} {G : (ℕ → ℝ) → Prop} : GoodAll p G [] := by
  intro T hT; simp at hT

theorem goodAll_cons {p : Par} {G : (ℕ → ℝ) → Prop} {T : ℕ} {hs : List ℕ} (h : Good p G T) (hh : GoodAll p G hs) :
    GoodAll p G (T :: hs) := by
  intro T' hT'
  rcases List.mem_cons.1 hT' with rfl | h'
  · exact h
  · exact hh T' h'

end Delta5.N7acc.M1.Gen
