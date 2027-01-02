import Mathlib
import LRSpectrumFull.Delta5.N7.KC2.LeafIds

/-!
# N7.KC2.LeafLoops: the four identity loops of the KC2 leaf, as raw arithmetic facts (KC2_IMPL, 2027-01-02)

`loopV`, `loopC`, `loopB`, `loopA` (Defs) OR every failed check into `bad`.  Each lemma below says: the loop returns `0` implies `bad = 0` and the
raw identity `r + D1 = D2 + Z` (or the triple identity) holds for every loop index, with `r` a digit of the shifted lemma stack `K'`.
`loopB'`/`loopA'` are the same loops with the recursion major premise as a separate argument (the bodies mention `m`), `loopX_eq` is `rfl`.
-/

namespace KC2
open Delta5.N7acc Delta5.N7acc.Q Delta5.N7acc.M1

local macro "DIG(" p:term "," t:term "," i:term ")" : term =>
  `(Nat.mod (Nat.shiftRight $t (Nat.mul (Par.RS $p) $i)) (Par.X $p))
local macro "DIGK(" p:term "," t:term "," i:term ")" : term =>
  `(Nat.shiftRight (Nat.land $t (Nat.shiftLeft (Par.Xm1 $p) (Nat.mul (Par.RS $p) $i))) (Nat.mul (Par.RS $p) $i))
local macro "FLD(" s:term "," i:term ")" : term => `(Nat.mod (Nat.shiftRight $s (Nat.mul 16 $i)) 65536)

def loopB' (p : KC2.Par) (K WT VT AS BS m nA nB nval n : ℕ) : ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat) (fun CUR bad => loopC p K WT VT AS BS m nB nval (Nat.mul nA nB) CUR bad)
    (fun b ih CUR bad => ih (Nat.shiftRight CUR 32)
      (Nat.lor bad (Nat.lor (Nat.sub (Nat.succ (Nat.mod CUR 65536)) nB)
        (Nat.xor (Nat.add DIGK(p, K, FLD(CUR, 1)) DIG(p, WT, Nat.add m FLD(BS, Nat.mod CUR 65536)))
                 (Nat.add DIG(p, WT, Nat.add m b) p.Z)))))
    n

lemma loopB_eq (p : KC2.Par) (K WT VT AS BS m nA nB nval CUR bad : ℕ) :
    loopB p K WT VT AS BS m nA nB nval CUR bad = loopB' p K WT VT AS BS m nA nB nval m CUR bad := rfl

def loopA' (p : KC2.Par) (K WT VT AS BS m nA nB nval n : ℕ) : ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat) (fun CUR bad => loopB p K WT VT AS BS m nA nB nval CUR bad)
    (fun a ih CUR bad => ih (Nat.shiftRight CUR 32)
      (Nat.lor bad (Nat.lor (Nat.sub (Nat.succ (Nat.mod CUR 65536)) nA)
        (Nat.xor (Nat.add DIGK(p, K, FLD(CUR, 1)) DIG(p, WT, a))
                 (Nat.add DIG(p, WT, FLD(AS, Nat.mod CUR 65536)) p.Z)))))
    n

lemma loopA_eq (p : KC2.Par) (K WT VT AS BS m nA nB nval CUR bad : ℕ) :
    loopA p K WT VT AS BS m nA nB nval CUR bad = loopA' p K WT VT AS BS m nA nB nval m CUR bad := rfl

lemma lor_zero' {a b : ℕ} (h : Nat.lor a b = 0) : a = 0 ∧ b = 0 := lor_zero a b h

/-! ### raw facts -/

variable (p : Q.Par) (T K' : ℕ)

/-- triple identity at index `i` -/
def FactV (VT i : ℕ) : Prop :=
  ∃ s1 s2 s3, dgT p K' s1 + dgT p K' s2 + dgT p K' s3 = dgT p VT i + 2 * (p.bones + p.XL)

/-- core identity at pair `(i, j)` -/
def FactC (WT AS BS m nB q : ℕ) : Prop :=
  fld AS (q / nB) < m ∧ fld BS (q % nB) < m ∧
    ∃ s, dgT p K' s + dgT p WT (fld AS (q / nB)) = dgT p WT (m + fld BS (q % nB)) + (p.bones + p.XL)

def FactB (WT BS m nB b : ℕ) : Prop :=
  ∃ j s, j < nB ∧ dgT p K' s + dgT p WT (m + fld BS j) = dgT p WT (m + b) + (p.bones + p.XL)

def FactA (WT AS nA a : ℕ) : Prop :=
  ∃ i s, i < nA ∧ dgT p K' s + dgT p WT a = dgT p WT (fld AS i) + (p.bones + p.XL)

variable (kp : KC2.Par) (hp : PF p) (hc : Compat kp p) (hz2 : kp.Z2 = 2 * (p.bones + p.XL))

include hp hc hz2

lemma loopV_facts (VT : ℕ) : ∀ (n CUR bad : ℕ), loopV kp K' VT n CUR bad = 0 → bad = 0 ∧ ∀ i < n, FactV p K' VT i := by
  intro n
  induction n with
  | zero => intro CUR bad h; exact ⟨h, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | succ n ih =>
    intro CUR bad h
    have h1 : loopV kp K' VT n (Nat.shiftRight CUR 48)
        (Nat.lor bad (Nat.xor
          (Nat.add (Nat.add DIGK(kp, K', Nat.mod CUR 65536) DIGK(kp, K', FLD(CUR, 1))) DIGK(kp, K', FLD(CUR, 2)))
          (Nat.add DIG(kp, VT, n) kp.Z2))) = 0 := h
    obtain ⟨h2, h3⟩ := ih _ _ h1
    obtain ⟨hb, hx⟩ := lor_zero' h2
    refine ⟨hb, fun i hi => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hlt | rfl
    · exact h3 i hlt
    · have e := xor_zero_eq hx
      simp only [digK_eq kp p hp hc, dig_eq kp p hp hc, hz2] at e
      exact ⟨_, _, _, e⟩

lemma loopC_facts (WT VT AS BS m nB nval : ℕ) : ∀ (n CUR bad : ℕ), loopC kp K' WT VT AS BS m nB nval n CUR bad = 0 →
    bad = 0 ∧ (∀ q < n, FactC p K' WT AS BS m nB q) ∧ ∀ i < nval, FactV p K' VT i := by
  intro n
  induction n with
  | zero =>
    intro CUR bad h
    obtain ⟨h1, h2⟩ := loopV_facts p K' kp hp hc hz2 VT nval CUR bad h
    exact ⟨h1, fun q hq => absurd hq (Nat.not_lt_zero _), h2⟩
  | succ n ih =>
    intro CUR bad h
    have h1 : loopC kp K' WT VT AS BS m nB nval n (Nat.shiftRight CUR 16)
        (Nat.lor bad (Nat.lor
          (Nat.lor (Nat.sub (Nat.succ FLD(AS, Nat.div n nB)) m) (Nat.sub (Nat.succ FLD(BS, Nat.mod n nB)) m))
          (Nat.xor (Nat.add DIGK(kp, K', Nat.mod CUR 65536) DIG(kp, WT, FLD(AS, Nat.div n nB)))
                   (Nat.add DIG(kp, WT, Nat.add m FLD(BS, Nat.mod n nB)) kp.Z)))) = 0 := h
    obtain ⟨h2, h3, h4⟩ := ih _ _ h1
    obtain ⟨hb, hx⟩ := lor_zero' h2
    obtain ⟨hlt, hx⟩ := lor_zero' hx
    obtain ⟨hA, hB⟩ := lor_zero' hlt
    refine ⟨hb, fun q hq => ?_, h4⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hq with hlt' | rfl
    · exact h3 q hlt'
    · have e := xor_zero_eq hx
      simp only [digK_eq kp p hp hc, dig_eq kp p hp hc, hc.hZ] at e
      have hA' : fld AS (q / nB) < m := by
        exact Nat.lt_of_succ_le (Nat.sub_eq_zero_iff_le.1 hA)
      have hB' : fld BS (q % nB) < m := by
        exact Nat.lt_of_succ_le (Nat.sub_eq_zero_iff_le.1 hB)
      exact ⟨hA', hB', _, e⟩

lemma loopB'_facts (WT VT AS BS m nA nB nval : ℕ) : ∀ (n CUR bad : ℕ), loopB' kp K' WT VT AS BS m nA nB nval n CUR bad = 0 →
    bad = 0 ∧ (∀ b < n, FactB p K' WT BS m nB b) ∧ (∀ q < nA * nB, FactC p K' WT AS BS m nB q) ∧
      ∀ i < nval, FactV p K' VT i := by
  intro n
  induction n with
  | zero =>
    intro CUR bad h
    obtain ⟨h1, h2, h3⟩ := loopC_facts p K' kp hp hc hz2 WT VT AS BS m nB nval (Nat.mul nA nB) CUR bad h
    exact ⟨h1, fun b hb => absurd hb (Nat.not_lt_zero _), h2, h3⟩
  | succ n ih =>
    intro CUR bad h
    have h1 : loopB' kp K' WT VT AS BS m nA nB nval n (Nat.shiftRight CUR 32)
        (Nat.lor bad (Nat.lor (Nat.sub (Nat.succ (Nat.mod CUR 65536)) nB)
          (Nat.xor (Nat.add DIGK(kp, K', FLD(CUR, 1)) DIG(kp, WT, Nat.add m FLD(BS, Nat.mod CUR 65536)))
                   (Nat.add DIG(kp, WT, Nat.add m n) kp.Z)))) = 0 := h
    obtain ⟨h2, h3, h4, h5⟩ := ih _ _ h1
    obtain ⟨hb, hx⟩ := lor_zero' h2
    obtain ⟨hj, hx⟩ := lor_zero' hx
    refine ⟨hb, fun b hb' => ?_, h4, h5⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hb' with hlt' | rfl
    · exact h3 b hlt'
    · have e := xor_zero_eq hx
      simp only [digK_eq kp p hp hc, dig_eq kp p hp hc, hc.hZ] at e
      have hj' : Nat.mod CUR 65536 < nB := by
        exact Nat.lt_of_succ_le (Nat.sub_eq_zero_iff_le.1 hj)
      exact ⟨_, _, hj', e⟩

lemma loopA'_facts (WT VT AS BS m nA nB nval : ℕ) : ∀ (n CUR bad : ℕ), loopA' kp K' WT VT AS BS m nA nB nval n CUR bad = 0 →
    bad = 0 ∧ (∀ a < n, FactA p K' WT AS nA a) ∧ (∀ b < m, FactB p K' WT BS m nB b) ∧
      (∀ q < nA * nB, FactC p K' WT AS BS m nB q) ∧ ∀ i < nval, FactV p K' VT i := by
  intro n
  induction n with
  | zero =>
    intro CUR bad h
    have h' : loopB' kp K' WT VT AS BS m nA nB nval m CUR bad = 0 := h
    obtain ⟨h1, h2, h3, h4⟩ := loopB'_facts p K' kp hp hc hz2 WT VT AS BS m nA nB nval m CUR bad h'
    exact ⟨h1, fun a ha => absurd ha (Nat.not_lt_zero _), h2, h3, h4⟩
  | succ n ih =>
    intro CUR bad h
    have h1 : loopA' kp K' WT VT AS BS m nA nB nval n (Nat.shiftRight CUR 32)
        (Nat.lor bad (Nat.lor (Nat.sub (Nat.succ (Nat.mod CUR 65536)) nA)
          (Nat.xor (Nat.add DIGK(kp, K', FLD(CUR, 1)) DIG(kp, WT, n))
                   (Nat.add DIG(kp, WT, FLD(AS, Nat.mod CUR 65536)) kp.Z)))) = 0 := h
    obtain ⟨h2, h3, h4, h5, h6⟩ := ih _ _ h1
    obtain ⟨hb, hx⟩ := lor_zero' h2
    obtain ⟨hj, hx⟩ := lor_zero' hx
    refine ⟨hb, fun a ha => ?_, h4, h5, h6⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 ha with hlt' | rfl
    · exact h3 a hlt'
    · have e := xor_zero_eq hx
      simp only [digK_eq kp p hp hc, dig_eq kp p hp hc, hc.hZ] at e
      have hj' : Nat.mod CUR 65536 < nA := by
        exact Nat.lt_of_succ_le (Nat.sub_eq_zero_iff_le.1 hj)
      exact ⟨_, _, hj', e⟩

/-- the whole identity chain of the leaf: `loopA` returns `0` -/
theorem loopA_facts (WT VT AS BS m nA nB nval CUR : ℕ) (h : loopA kp K' WT VT AS BS m nA nB nval CUR 0 = 0) :
    (∀ a < m, FactA p K' WT AS nA a) ∧ (∀ b < m, FactB p K' WT BS m nB b) ∧
      (∀ q < nA * nB, FactC p K' WT AS BS m nB q) ∧ ∀ i < nval, FactV p K' VT i := by
  obtain ⟨-, h2, h3, h4, h5⟩ := loopA'_facts p K' kp hp hc hz2 WT VT AS BS m nA nB nval m CUR 0 h
  exact ⟨h2, h3, h4, h5⟩

end KC2

#print axioms KC2.loopA_facts
