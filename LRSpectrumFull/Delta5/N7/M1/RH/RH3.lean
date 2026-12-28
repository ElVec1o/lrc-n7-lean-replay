import Mathlib
import LRSpectrumFull.Delta5.N7.M1.RH.RH2

/-!
# N7.M1.RH.RH3: the low 32 bits of lemma and leaf tokens are irrelevant (RH_DICT, 2026-12-27, Sonnet 5.5)

Rule S of OPUS_READER: the converter (`wconv2 renonce=...`) replaces the free low 32 bits of every lemma token `6 H` and of
every flag-4 leaf token `SL` by a counter, so that no two big literals of a module share their low 64-bit word (the kernel
hashes a `Nat` literal by its low 64 bits only).  Both readers drop those bits: `lemR` starts with `H >>> 32` and
`walkRH`/`loopRH` pass `SL >>> 32` to `leafRAux`.  So the renonced stream and the original stream give the same walker
behaviour, and no soundness statement is touched.
-/

namespace Delta5.N7acc.M1
open Delta5.N7acc Delta5.N7acc.Q

theorem renonce_shr (H c : ℕ) (hc : c < 2 ^ 32) :
    Nat.shiftRight (Nat.shiftRight H 32 * 2 ^ 32 + c) 32 = Nat.shiftRight H 32 := by
  have e : ∀ a b : ℕ, Nat.shiftRight a b = a / 2 ^ b := fun a b => Nat.shiftRight_eq_div_pow a b
  rw [e, e]
  have h : (0 : ℕ) < 2 ^ 32 := by positivity
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ h, Nat.div_eq_of_lt hc, Nat.zero_add]

/-- a lemma token with any replacement of its low 32 bits is read exactly as the original -/
theorem lemR_renonce (p : Par) (T K H c : ℕ) (hc : c < 2 ^ 32) :
    lemR p T K (Nat.shiftRight H 32 * 2 ^ 32 + c) = lemR p T K H := by
  unfold lemR
  simp only [renonce_shr H c hc]

/-- the same for the leaf token of flag 4 (the walker uses only `SL >>> 32`) -/
theorem leaf_renonce (SL c : ℕ) (hc : c < 2 ^ 32) :
    Nat.shiftRight (Nat.shiftRight SL 32 * 2 ^ 32 + c) 32 = Nat.shiftRight SL 32 := renonce_shr SL c hc

end Delta5.N7acc.M1

#print axioms Delta5.N7acc.M1.lemR_renonce
#print axioms Delta5.N7acc.M1.leaf_renonce
