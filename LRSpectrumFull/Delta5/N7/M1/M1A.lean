import Mathlib
import LRSpectrumFull.Delta5.N7.WLeafQ3C
import LRSpectrumFull.Delta5.K5.St9.Cluster9

/-!
# N7.M1.M1A: goal, domain, guarded reader, row evaluation (LEAN_M1, 2026-12-27, Sonnet 5.5)

NOT COMPILED (written under a write-only brief).  No sorry, no axiom, no native_decide.
Specification: ROUND7/OPUS_M1/REPORT.md and M1.lean.draft.

* `DomW`, `GoodW`, `GoalW`: the domain (box, rho_i > 0, rho sorted) INSIDE the goal (defect (i) of LINK_SCOPE's `LinkKit`).
* `wguard`, `readWitV`, `readWitQ3V`, `LeafV`, `RdSoundV`: the guarded reader (defect (ii): kind-0 digits in {1,2,3}, `k <= n-1`,
  list id in the used set `U`).
* `CascOKOn H U`: the cascade list statements of the lists actually used (the only external input).
* row evaluation lemmas (`evalRow_ent`, `evalRow_pr`, `readSigned_len`, `readNats_len`).

Variable convention (WLeaf rows): `rho_i = x (i - 2)`, `y_i = x (n + i - 3)`, `i = 2..n`, `nv = 2 (n - 1)`.
-/

open CoveringAtInfinity

namespace Delta5.N7acc.M1
open Delta5.N7acc Delta5.N7acc.Q

/-! ## goal and domain -/

/-- box, `rho_i > 0`, `rho` sorted (runner 2 slowest).  `y <= rho` is not needed. -/
def DomW (H : Hdr) (x : ℕ → ℝ) : Prop :=
  Box x ∧ (∀ i, 2 ≤ i → i ≤ H.n → 0 < x (i - 2)) ∧ (∀ i, 2 ≤ i → i < H.n → x (i - 1) ≤ x (i - 2))

/-- some window `(j, a8, b8)` has a time `s in [a8/9, b8/9]` with every free runner at distance `>= 1/9`. -/
def GoodW (H : Hdr) (x : ℕ → ℝ) : Prop :=
  ∃ w ∈ H.wins, ∃ s : ℝ, ((w.2.1 : ℤ) : ℝ) / 9 ≤ s ∧ s ≤ ((w.2.2 : ℤ) : ℝ) / 9 ∧
    ∀ i, 2 ≤ i → i ≤ H.n → 1 / 9 ≤ nd ((s + ((w.1 : ℤ) : ℝ) * x (H.n + i - 3)) / x (i - 2))

/-- THE goal of the link: the domain is inside the goal. -/
def GoalW (H : Hdr) (x : ℕ → ℝ) : Prop := DomW H x → GoodW H x

/-- phase of runner `i` at dilation `j`: `j y_i / rho_i` -/
noncomputable def phiW (H : Hdr) (x : ℕ → ℝ) (j : ℝ) (i : ℕ) : ℝ := j * x (H.n + i - 3) / x (i - 2)

/-! ## header sanity -/

/-- header sanity, decidable (`by decide` on the literal headers) -/
def HdrOK (H : Hdr) : Prop :=
  2 ≤ H.n ∧ H.nv = 2 * (H.n - 1) ∧ H.sc = 9 ∧ H.unit = false ∧
  (∀ w ∈ H.wins, w.2.1 < w.2.2) ∧
  (∀ L ∈ H.lists, 2 ≤ L.1 ∧ L.1 + 1 ≤ H.n ∧ ∀ e ∈ L.2, 1 ≤ e.1)

instance (H : Hdr) : Decidable (HdrOK H) := by
  unfold HdrOK; infer_instance

/-- list entries `(j, kappa)` as in `RiffordN6D9.St` -/
def entN (e : ℤ × ℤ) : ℕ × ℤ := (e.1.toNat, e.2)

/-! ## the guarded reader -/

/-- kind 0: `k <= n - 1`, and for `bid > 0` every base-4 digit of `bid` below `|G| = n - 1 - k` is in `{1,2,3}`.
Without it the reader accepts `bid = 4^|G|` (all digits 0), whose facets are `|G|` zero rows. -/
def k0okB (H : Hdr) (bid k : ℕ) : Bool :=
  Nat.ble (k + 1) H.n &&
    (Nat.beq bid 0 || (List.range (H.n - 1 - k)).all fun q => !Nat.beq ((bid / 4 ^ q) % 4) 0)

/-- kind 2: the list id must be one of the used ids `U`. -/
def wguard (H : Hdr) (U : List ℕ) : List ℕ → Bool
  | 0 :: bid :: k :: _ => k0okB H bid k
  | 2 :: lid :: _ => decide (lid ∈ U)
  | _ => true

def readWitV (H : Hdr) (U : List ℕ) (ts : List ℕ) : Option (Wit × List ℕ) :=
  if wguard H U ts = true then readWit H ts else none

/-- the fast reader run by the new walker -/
def readWitQ3V (H : Hdr) (U : List ℕ) (p : Par) (ts : List ℕ) : Option (ℕ × ℕ × List ℕ) :=
  if wguard H U ts = true then readWitQ3 H p ts else none

/-- leaf predicate delivered by the walker (`runChunkH`) -/
def LeafV (H : Hdr) (U : List ℕ) (fs : List (List ℤ)) : Prop :=
  ∃ ts wt ts', readWitV H U ts = some (wt, ts') ∧ fs = wt.fs H.nv

def RdSoundV (H : Hdr) (U : List ℕ) (p : Par) (rd : List ℕ → Option (ℕ × ℕ × List ℕ)) : Prop :=
  ∀ ts FT nfs ts', rd ts = some (FT, nfs, ts') →
    ∃ wt, readWitV H U ts = some (wt, ts') ∧ FTok p FT nfs (wt.fs H.nv)

theorem rdSoundV_readWitQ3V (H : Hdr) (U : List ℕ) (p : Par) (hp : PF p) : RdSoundV H U p (readWitQ3V H U p) := by
  intro ts FT nfs ts' h
  unfold readWitQ3V at h
  by_cases hg : wguard H U ts = true
  · rw [if_pos hg] at h
    obtain ⟨wt, hr, hft⟩ := rdSound_readWitQ3 H p hp ts FT nfs ts' h
    refine ⟨wt, ?_, hft⟩
    unfold readWitV
    rw [if_pos hg]
    exact hr
  · rw [if_neg hg] at h
    simp at h

/-- the only facts the reader cannot prove: the statements of the cascade lists actually used -/
def CascOKOn (H : Hdr) (U : List ℕ) : Prop :=
  ∀ lid ∈ U, ∀ L, H.lists[lid]? = some L → RiffordN6D9.St (L.1 - 1) (L.2.map entN)

/-! ## token reader lengths -/

theorem readSigned_len : ∀ (k : ℕ) (ts : List ℕ) (r : List ℤ) (ts' : List ℕ),
    readSigned k ts = some (r, ts') → r.length = k
  | 0, ts, r, ts', h => by
    simp only [readSigned, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, _⟩ := h
    rfl
  | k + 1, [], r, ts', h => by simp [readSigned] at h
  | k + 1, u :: ts, r, ts', h => by
    simp only [readSigned] at h
    cases hr : readSigned k ts with
    | none => rw [hr] at h; simp at h
    | some q =>
      obtain ⟨r0, ts0⟩ := q
      rw [hr] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have := readSigned_len k ts r0 ts0 hr
      simp [this]

theorem readNats_len : ∀ (k : ℕ) (ts : List ℕ) (r : List ℕ) (ts' : List ℕ),
    readNats k ts = some (r, ts') → r.length = k
  | 0, ts, r, ts', h => by
    simp only [readNats, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, _⟩ := h
    rfl
  | k + 1, [], r, ts', h => by simp [readNats] at h
  | k + 1, u :: ts, r, ts', h => by
    simp only [readNats] at h
    cases hr : readNats k ts with
    | none => rw [hr] at h; simp at h
    | some q =>
      obtain ⟨r0, ts0⟩ := q
      rw [hr] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have := readNats_len k ts r0 ts0 hr
      simp [this]

/-! ## row evaluation -/

theorem lin_single (nv q : ℕ) (c : ℤ) (hq : q ≤ nv) (x : ℕ → ℝ) :
    lin nv (fun t => if q = t then c else 0) x = if q = 0 then (c : ℝ) else (c : ℝ) * x (q - 1) := by
  simp only [lin]
  by_cases h0 : q = 0
  · subst h0
    rw [Finset.sum_eq_zero]
    · simp
    · intro v _
      rw [if_neg (by omega)]
      simp
  · have hs : ∑ v ∈ Finset.range nv, (((if q = v + 1 then c else 0 : ℤ)) : ℝ) * x v = (c : ℝ) * x (q - 1) := by
      rw [Finset.sum_eq_single (q - 1)]
      · rw [if_pos (by omega)]
      · intro v _ hv
        rw [if_neg (by omega)]
        simp
      · intro hv
        exfalso
        apply hv
        rw [Finset.mem_range]
        omega
    rw [hs, if_neg h0, if_neg h0]
    simp

/-- evaluation of a sparse row -/
theorem evalRow_ent (nv : ℕ) (es : List (ℕ × ℤ)) (x : ℕ → ℝ) (h : ∀ p ∈ es, p.1 ≤ nv) :
    evalRow nv (ent nv es) x =
      (es.map fun p => if p.1 = 0 then (p.2 : ℝ) else (p.2 : ℝ) * x (p.1 - 1)).sum := by
  unfold ent
  rw [eval_mk]
  induction es with
  | nil => simp [lin]
  | cons q es ih =>
    have hq : q.1 ≤ nv := h q List.mem_cons_self
    have hes : ∀ p ∈ es, p.1 ≤ nv := fun p hp => h p (List.mem_cons_of_mem _ hp)
    have e : (fun t => (((q :: es).map fun p => if p.1 = t then p.2 else 0).sum)) =
        fun t => (if q.1 = t then q.2 else 0) + ((es.map fun p => if p.1 = t then p.2 else 0).sum) := by
      funext t
      simp [List.map_cons, List.sum_cons]
    rw [e, lin_add, lin_single nv q.1 q.2 hq, ih hes]
    simp [List.map_cons, List.sum_cons]

theorem evalRow_pr (nv : ℕ) (a b jf : Row) (x : ℕ → ℝ) :
    evalRow nv (pr nv a b jf) x = evalRow nv b x - evalRow nv a x - evalRow nv jf x := by
  rw [pr, eval_mk]
  have e1 := lin_sub nv (fun t => cf b t - cf a t) (cf jf) x
  have e2 := lin_sub nv (cf b) (cf a) x
  rw [e1, e2]
  rfl

/-- a row of zeros evaluates to 0 -/
theorem evalRow_allzero (nv : ℕ) (r : Row) (h : r.all (· == 0) = true) (x : ℕ → ℝ) : evalRow nv r x = 0 := by
  have hc : ∀ t, cf r t = 0 := by
    intro t
    unfold cf
    by_cases ht : t < r.length
    · rw [List.getD_eq_getElem _ _ ht]
      have := (List.all_eq_true.1 h) (r[t]) (List.getElem_mem ht)
      simpa using this
    · rw [List.getD_eq_default _ _ (by omega)]
  unfold evalRow lin
  simp [hc]

/-- single constant, one or two variable entries (the shapes of `k0`, `k2Ent`) -/
theorem ev_const (nv : ℕ) (a : ℤ) (x : ℕ → ℝ) : evalRow nv (ent nv [(0, a)]) x = (a : ℝ) := by
  rw [evalRow_ent nv [(0, a)] x (by intro p hp; simp only [List.mem_singleton] at hp; rw [hp]; exact Nat.zero_le _)]
  simp

theorem ev_ent1 (nv a : ℕ) (ha : 1 ≤ a) (haN : a ≤ nv) (c1 : ℤ) (x : ℕ → ℝ) :
    evalRow nv (ent nv [(a, c1)]) x = (c1 : ℝ) * x (a - 1) := by
  rw [evalRow_ent nv [(a, c1)] x (by intro p hp; simp only [List.mem_singleton] at hp; rw [hp]; exact haN)]
  simp [show a ≠ 0 by omega]

theorem ev_ent2 (nv a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (haN : a ≤ nv) (hbN : b ≤ nv) (c1 c2 : ℤ) (x : ℕ → ℝ) :
    evalRow nv (ent nv [(a, c1), (b, c2)]) x = (c1 : ℝ) * x (a - 1) + (c2 : ℝ) * x (b - 1) := by
  rw [evalRow_ent nv [(a, c1), (b, c2)] x (by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact haN
    · exact hbN)]
  simp [show a ≠ 0 by omega, show b ≠ 0 by omega]

theorem ev_ent3 (nv a b c : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (haN : a ≤ nv) (hbN : b ≤ nv) (hcN : c ≤ nv)
    (c1 c2 c3 : ℤ) (x : ℕ → ℝ) :
    evalRow nv (ent nv [(a, c1), (b, c2), (c, c3)]) x =
      (c1 : ℝ) * x (a - 1) + (c2 : ℝ) * x (b - 1) + (c3 : ℝ) * x (c - 1) := by
  rw [evalRow_ent nv [(a, c1), (b, c2), (c, c3)] x (by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact haN
    · exact hbN
    · exact hcN)]
  simp [show a ≠ 0 by omega, show b ≠ 0 by omega, show c ≠ 0 by omega, add_assoc]

/-- const and one variable (kind 2, entry `none`) -/
theorem ev_const1 (nv a : ℕ) (ha : 1 ≤ a) (haN : a ≤ nv) (c0 c1 : ℤ) (x : ℕ → ℝ) :
    evalRow nv (ent nv [(0, c0), (a, c1)]) x = (c0 : ℝ) + (c1 : ℝ) * x (a - 1) := by
  rw [evalRow_ent nv [(0, c0), (a, c1)] x (by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact Nat.zero_le _
    · exact haN)]
  simp [show a ≠ 0 by omega]

/-- the two constants of `Hdr` at a hypothesis-checked header -/
theorem sc_cast (H : Hdr) (h : H.sc = 9) : ((H.sc : ℤ) : ℝ) = 9 := by
  rw [h]; norm_num

end Delta5.N7acc.M1
