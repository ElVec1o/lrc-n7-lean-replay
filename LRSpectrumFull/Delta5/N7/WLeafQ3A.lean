import Mathlib
import LRSpectrumFull.Delta5.N7.WLeafQ2P

/-!
# N7.WLeafQ3A: the hybrid witness reader `readWitQ2` and its soundness `RdSound` (LEAN_WLEAFQ3, 2026-12-26)

`readWitQ2 H p` = the verified reader `readWit` (rows as `List ℤ`, exactly the semantic object), followed by a runtime fit check of every
facet row (`length = L`, `|coefficient| < 2^BE`) and packing of the rows into the facet table (row `i` at slot `i`).
`rdSound_readWitQ2` discharges the hypothesis `RdSound H p rd` of `walk_loop_sound2` / `runChunkQ2_sound`; final theorem
`runChunkQ3_sound` (parameters from `mkPar`, `parOK` checked).  Mathlib + WLeafQ2P only.
-/

namespace Delta5.N7acc.Q
open Delta5.N7acc

/-- runtime fit check of a row -/
def fitRowB (p : Par) (r : List ℤ) : Bool :=
  Nat.beq r.length p.L && (List.range p.L).all fun l => decide (cf r l < (p.beta : ℤ)) && decide (-(p.beta : ℤ) < cf r l)

lemma fitRowB_sound (p : Par) (r : List ℤ) (h : fitRowB p r = true) : RowFit p r := by
  unfold fitRowB at h
  simp only [Bool.and_eq_true, Nat.beq_eq, List.all_eq_true, decide_eq_true_eq, List.mem_range] at h
  obtain ⟨h1, h2⟩ := h
  refine ⟨h1, fun l hl => ?_⟩
  have := h2 l hl
  exact abs_lt.2 ⟨this.2, this.1⟩

/-- the facet table of a row list: row `i` at slot `i` (bottom = head) -/
def packList (p : Par) (fs : List (List ℤ)) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun r _ ih => Nat.add (Nat.shiftLeft ih p.RS) (rowNatQ p r)) fs

lemma packList_cons (p : Par) (r : List ℤ) (rs : List (List ℤ)) :
    packList p (r :: rs) = cutRow p (packList p rs) (rowNatQ p r) := rfl

lemma packList_slot (p : Par) (hp : PF p) : ∀ fs : List (List ℤ), (∀ r ∈ fs, RowFit p r) →
    ∀ i < fs.length, dg p.X (packList p fs) i = rowNatQ p (fs.getD i []) := by
  intro fs
  induction fs with
  | nil => intro _ i hi; simp at hi
  | cons r rs ih =>
    intro hfit i hi
    have hr := hfit r (by simp)
    have hlt : rowNatQ p r < p.X := (validRow_rowNatQ p hp r hr).1
    rw [packList_cons]
    cases i with
    | zero =>
      have := dg_zero_X p hp (packList p rs) _ hlt
      simpa [dgT, cutRow] using this
    | succ i =>
      have := dg_succ_X p hp (packList p rs) _ hlt i
      have h2 := ih (fun r' hr' => hfit r' (by simp [hr'])) i (by simpa using hi)
      simp only [dgT] at this
      unfold cutRow
      rw [this, h2]
      simp

/-- the hybrid witness reader -/
def readWitQ2 (H : Hdr) (p : Par) (ts : List ℕ) : Option (ℕ × ℕ × List ℕ) :=
  match readWit H ts with
  | none => none
  | some (wt, ts') =>
    let fs := wt.fs H.nv
    if fs.all (fitRowB p) then some (packList p fs, fs.length, ts') else none

theorem rdSound_readWitQ2 (H : Hdr) (p : Par) (hp : PF p) : RdSound H p (readWitQ2 H p) := by
  intro ts FT nfs ts' h
  unfold readWitQ2 at h
  cases hr : readWit H ts with
  | none => rw [hr] at h; simp at h
  | some r =>
    obtain ⟨wt, ts1⟩ := r
    rw [hr] at h
    simp only [] at h
    by_cases hall : (wt.fs H.nv).all (fitRowB p) = true
    · rw [if_pos hall] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      have hfit : ∀ r ∈ wt.fs H.nv, RowFit p r := by
        intro r hr'
        exact fitRowB_sound p r (List.all_eq_true.1 hall r hr')
      exact ⟨wt, rfl, ⟨rfl, hfit, fun i hi => packList_slot p hp _ hfit i hi⟩⟩
    · rw [if_neg hall] at h; simp at h

/-- the chunk checker with the hybrid reader -/
def runChunkQ3 (H : Hdr) (p : Par) (fuel : ℕ) (toks : List ℕ) (T0 n0 : ℕ) : Bool :=
  runChunkQ2 (readWitQ2 H p) p fuel toks T0 n0

theorem runChunkQ3_sound (H : Hdr) (W L BE MB IB : ℕ) (hok : parOK (mkPar W L BE MB IB) = true)
    (fuel : ℕ) (toks : List ℕ) (T0 n0 : ℕ) (h : runChunkQ3 H (mkPar W L BE MB IB) fuel toks T0 n0 = true) :
    ∃ os : List OQ, (∀ x, Box x → Cell ((mkPar W L BE MB IB).L - 1) (rowsOf (mkPar W L BE MB IB) T0 n0) x →
        ∃ o ∈ os, OQholds (mkPar W L BE MB IB) o x) ∧ (∀ o ∈ os, OQok H o) := by
  have hp := pf_mk W L BE MB IB hok
  exact runChunkQ2_sound H _ hp _ (rdSound_readWitQ2 H _ hp) fuel toks T0 n0 h

end Delta5.N7acc.Q

#print axioms Delta5.N7acc.Q.rdSound_readWitQ2
#print axioms Delta5.N7acc.Q.runChunkQ3_sound
