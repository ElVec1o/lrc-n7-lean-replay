import Mathlib
import LRSpectrumFull.Delta5.Packed.Ext1
import LRSpectrumFull.Delta5.N7K4S.CSem

/-!
# K5.CLeaf: the counted leaf (Lemma C, `leafC_sound`) inside the packed zone checker

Packed state `(M, X)` as in `Packed.Core2`.  A counted leaf token is the two fixed 320-bit tokens
* header: kind `4` (bits 0-3), `f` (4-7), `g` (8-11), `m_i` at bits `32 + 32 i` (`i <= 7 - f`);
* counts: `n_k` at bits `32 k` (`k < f - g`);
and is tested by the existing exact `CCore.leafCOK` on the exact matrix `toMat M` whose digit `k` is `lane_k / 2^40`
(a lane `>= INF` or `= 0` is the digit `0`, "unbounded").  `ValidL M z` gives `Valid (toMat M) z`, so `leafC_sound` applies.
Compact format: tag `0` (2 bits) `f` (3) `g` (3) `wm` (6) `m_0..m_{7-f}` (`wm` bits each) `wn` (6) `n_1..n_{f-g}` (`wn` bits each).
The decoder is untrusted: soundness is about the fixed stream it produces.
-/

namespace Delta5.K5
open Delta5.Packed
open Delta5.N7K4 (Valid Hit buildN build dig)

/-! ## the exact matrix of a lane matrix -/

/-- the digit of lane `k` -/
def dgt (M k : Nat) : Nat :=
  cond (Nat.blt (lane M k) INF) (Nat.add (Nat.shiftLeft (lane M k) 128) ONEK) 0

def toMat (M : Nat) : Nat := build (dgt M)

theorem dgt_lt (M k : ℕ) : dgt M k < Delta5.N7K4.TT := by
  unfold dgt
  cases hb : Nat.blt (lane M k) INF
  · simp only [cond_false]; decide
  · simp only [cond_true]
    have h1 : lane M k < INF := (by simpa only [Nat.blt_eq] using hb)
    have h2 : INF = 2 ^ 62 := INF_eq
    rw [h2] at h1
    have hT : Delta5.N7K4.TT = 2 ^ 256 := TT_eq'
    rw [hT, shl_def, Nat.shiftLeft_eq, ONEK_eq]
    have : lane M k * 2 ^ 128 + 2 ^ 40 < 2 ^ 256 := by
      omega
    exact this

theorem buildN_lt (f : ℕ → ℕ) (hf : ∀ k, f k < Delta5.N7K4.TT) :
    ∀ n, buildN f n < Delta5.N7K4.TT ^ n := by
  intro n
  induction n with
  | zero => simp [buildN]
  | succ n ih =>
    simp only [buildN]
    have hT : 0 < Delta5.N7K4.TT ^ n := by
      have : 0 < Delta5.N7K4.TT := by decide
      positivity
    calc buildN f n + f n * Delta5.N7K4.TT ^ n < Delta5.N7K4.TT ^ n + f n * Delta5.N7K4.TT ^ n := by omega
      _ = (f n + 1) * Delta5.N7K4.TT ^ n := by ring
      _ ≤ Delta5.N7K4.TT * Delta5.N7K4.TT ^ n := Nat.mul_le_mul_right _ (hf n)
      _ = Delta5.N7K4.TT ^ (n + 1) := by ring

theorem dig_buildN (f : ℕ → ℕ) (hf : ∀ k, f k < Delta5.N7K4.TT) :
    ∀ n k, k < n → dig (buildN f n) k = f k := by
  intro n
  induction n with
  | zero => intro k hk; omega
  | succ n ih =>
    intro k hk
    simp only [buildN]
    have hTpos : 0 < Delta5.N7K4.TT := by decide
    have hlt := buildN_lt f hf n
    unfold dig
    by_cases hkn : k = n
    · subst hkn
      have h1 : (buildN f k + f k * Delta5.N7K4.TT ^ k) / Delta5.N7K4.TT ^ k = f k := by
        rw [Nat.add_mul_div_right _ _ (pow_pos hTpos k), Nat.div_eq_of_lt hlt, zero_add]
      rw [h1, Nat.mod_eq_of_lt (hf k)]
    · have hk' : k < n := by omega
      obtain ⟨d, hd⟩ : ∃ d, n = k + d + 1 := ⟨n - k - 1, by omega⟩
      have e1 : (buildN f n + f n * Delta5.N7K4.TT ^ n) / Delta5.N7K4.TT ^ k
          = buildN f n / Delta5.N7K4.TT ^ k + f n * Delta5.N7K4.TT ^ (d + 1) := by
        have : f n * Delta5.N7K4.TT ^ n = (f n * Delta5.N7K4.TT ^ (d + 1)) * Delta5.N7K4.TT ^ k := by
          rw [hd]; ring
        rw [this, Nat.add_mul_div_right _ _ (pow_pos hTpos k)]
      rw [e1]
      have e2 : f n * Delta5.N7K4.TT ^ (d + 1) = (f n * Delta5.N7K4.TT ^ d) * Delta5.N7K4.TT := by ring
      rw [e2, Nat.add_mul_mod_self_right]
      exact ih k hk'

/-- a lane matrix is valid for `z` ⟹ the exact matrix is -/
theorem valid_toMat (M : ℕ) (z : ℕ → ℝ) (hVL : ValidL M z) : Valid (toMat M) z := by
  intro k hk
  have hd : dig (toMat M) k = dgt M k := dig_buildN (dgt M) (dgt_lt M) 64 k hk
  rw [hd]
  unfold dgt
  cases hb : Nat.blt (lane M k) INF
  · simp only [cond_false]
    left; decide
  · simp only [cond_true]
    have h1 : lane M k < INF := (by simpa only [Nat.blt_eq] using hb)
    have hl : lane M k = ln M k := lane_eq M k
    have hT : Delta5.N7K4.T = 2 ^ 128 := T_eq'
    have hp : Delta5.N7K4.eP (Nat.add (Nat.shiftLeft (lane M k) 128) ONEK) = lane M k := by
      unfold Delta5.N7K4.eP
      rw [hT, ONEK_eq, shl_def, Nat.shiftLeft_eq]
      have h6 : (2 : ℕ) ^ 40 < 2 ^ 128 := Nat.pow_lt_pow_right (by norm_num) (by norm_num)
      show (lane M k * 2 ^ 128 + 2 ^ 40) / 2 ^ 128 = lane M k
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt h6, zero_add]
    have hq : Delta5.N7K4.eQ (Nat.add (Nat.shiftLeft (lane M k) 128) ONEK) = 2 ^ 40 := by
      unfold Delta5.N7K4.eQ
      rw [hT, ONEK_eq, shl_def, Nat.shiftLeft_eq]
      have h6 : (2 : ℕ) ^ 40 < 2 ^ 128 := Nat.pow_lt_pow_right (by norm_num) (by norm_num)
      rw [Nat.add_eq]
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h6]
    right
    rw [hp, hq, hl]
    have := hVL k hk (by rw [← hl]; exact h1)
    push_cast
    norm_num at this ⊢
    exact this

/-! ## the counted leaf test and the walker -/

/-- `n` fields of 32 bits starting at bit `o` -/
def lstF (t : Nat) : Nat → Nat → List Nat
  | _, 0 => []
  | o, n + 1 => fld t o 32 :: lstF t (Nat.add o 32) n

def leafKC (D M t nt : Nat) : Bool :=
  Delta5.N7K4S.CCore.leafCOK D (toMat M) (fld t 4 4) (fld t 8 4)
    (lstF t 32 (Nat.sub 8 (fld t 4 4))) (lstF nt 0 (Nat.sub (fld t 4 4) (fld t 8 4)))

def stepK (D : Nat) (rec : Nat → Nat → Nat → List (Nat × Nat) → Res) (M X code : Nat) (H : List (Nat × Nat)) : Res :=
  cond (Nat.beq (fld code 0 4) 4)
    (cond (leafKC D M (Nat.land code TMASK) (Nat.land (Nat.shiftRight code 320) TMASK))
      (some (Nat.shiftRight code 640, H)) none)
    (stepS D rec M X code H)

def goK (D n : Nat) : Nat → Nat → Nat → List (Nat × Nat) → Res :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → List (Nat × Nat) → Res) (fun _ _ _ _ => none) (fun _ ih => stepK D ih) n

def chkSK (D M X : Nat) (H : List (Nat × Nat)) (code : Nat) : Bool :=
  Option.casesOn (motive := fun _ => Bool) (goK D 200 M X code H) false
    (fun res => Nat.beq res.1 0 && List.casesOn (motive := fun _ => Bool) res.2 true (fun _ _ => false))

theorem stepK_sound (D : ℕ) (hD : 3 ≤ D) (rec : ℕ → ℕ → ℕ → List (ℕ × ℕ) → Res) (hrec : RecOK D rec)
    (M X code : ℕ) (H : List (ℕ × ℕ)) (res : ℕ × List (ℕ × ℕ)) (hM : InvM M)
    (h : stepK D rec M X code H = some res) :
    res.2.Sublist H ∧ ((∀ h ∈ H, SemP D h.1 h.2) → SemP D M X) := by
  unfold stepK at h
  cases hk : Nat.beq (fld code 0 4) 4
  · rw [hk] at h
    simp only [cond_false] at h
    exact stepS_sound D hD rec hrec M X code H res hM h
  · rw [hk] at h
    simp only [cond_true] at h
    cases hl : leafKC D M (Nat.land code TMASK) (Nat.land (Nat.shiftRight code 320) TMASK)
    · rw [hl] at h; simp at h
    · rw [hl] at h
      simp only [cond_true, Option.some.injEq] at h
      subst h
      refine ⟨List.Sublist.refl _, fun _ z hz0 hpos hVL _ => ?_⟩
      unfold leafKC at hl
      exact Delta5.N7K4S.CCore.leafC_sound D hD (toMat M) _ _ _ _ z hz0 hpos (valid_toMat M z hVL) hl

theorem goK_sound (D : ℕ) (hD : 3 ≤ D) (n : ℕ) : RecOK D (goK D n) := by
  induction n with
  | zero => intro M X c H res _ h; simp [goK] at h
  | succ n ih =>
    intro M X c H res hM h
    exact stepK_sound D hD (goK D n) ih M X c H res hM h

theorem chkSK_sem (D : ℕ) (hD : 3 ≤ D) (M X : ℕ) (H : List (ℕ × ℕ)) (code : ℕ) (hM : InvM M)
    (h : chkSK D M X H code = true) (hH : ∀ h ∈ H, SemP D h.1 h.2) : SemP D M X := by
  unfold chkSK at h
  cases hg : goK D 200 M X code H with
  | none => rw [hg] at h; simp at h
  | some res => exact (goK_sound D hD 200 M X code H res hM hg).2 hH

/-! ## compact decoder with the counted-leaf tag `0` -/

/-- counted leaf, after the 2-bit tag: (header token, count token, rest) -/
def cntTok (c : Nat) : Option (Nat × Nat × Nat) :=
  let c1 := Nat.shiftRight c 2
  let c2 := Nat.shiftRight c1 3
  let c3 := Nat.shiftRight c2 3
  let c4 := Nat.shiftRight c3 6
  match rdMs c4 (fld c3 0 6) (Nat.sub 8 (fld c1 0 3)) 32 with
  | (_, sp, c5) =>
    match rdMs (Nat.shiftRight c5 6) (fld c5 0 6) (Nat.sub (fld c1 0 3) (fld c2 0 3)) 0 with
    | (_, sp2, r) =>
      cond (Nat.ble (fld c3 0 6) 32 && Nat.ble (fld c5 0 6) 32)
        (some (Nat.add (Nat.add 4 (Nat.shiftLeft (fld c1 0 3) 4)) (Nat.add (Nat.shiftLeft (fld c2 0 3) 8) sp), sp2, r))
        none

def expStepK (rec : Nat → Nat → Nat → Option Nat) (c acc pos : Nat) : Option Nat :=
  cond (Nat.beq c 1) (some acc)
    (cond (Nat.beq (fld c 0 2) 0)
      (Option.casesOn (motive := fun _ => Option Nat) (cntTok c) none
        (fun r => cond (Nat.blt 0 r.2.2)
          (rec r.2.2 (Nat.add (Nat.add acc (Nat.shiftLeft r.1 pos)) (Nat.shiftLeft r.2.1 (Nat.add pos 320))) (Nat.add pos 640))
          none))
      (expStep rec c acc pos))

def expGoK (n : Nat) : Nat → Nat → Nat → Option Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Option Nat) (fun _ _ _ => none) (fun _ ih => expStepK ih) n

def expandK (c : Nat) : Option Nat := expGoK 8192 c 0 0

/-- the checker on a compact stream with counted leaves -/
def chkK (D M X : Nat) (H : List (Nat × Nat)) (c : Nat) : Bool :=
  Option.casesOn (motive := fun _ => Bool) (expandK c) false (fun code => chkSK D M X H code)

theorem chkK_sem (D : ℕ) (hD : 3 ≤ D) (M X : ℕ) (H : List (ℕ × ℕ)) (c : ℕ) (hM : InvM M)
    (h : chkK D M X H c = true) (hH : ∀ h ∈ H, SemP D h.1 h.2) : SemP D M X := by
  unfold chkK at h
  cases he : expandK c with
  | none => rw [he] at h; simp at h
  | some code =>
    rw [he] at h
    exact chkSK_sem D hD M X H code hM h hH

theorem piece_semK (M X c : ℕ) (H : List (ℕ × ℕ)) (hinv : invB M = true)
    (hchk : chkK 9 M X H c = true) (hH : AllP 9 H) : SemP 9 M X :=
  chkK_sem 9 (by norm_num) M X H c (invB_sound M hinv) hchk (allP_mem 9 H hH)

end Delta5.K5
