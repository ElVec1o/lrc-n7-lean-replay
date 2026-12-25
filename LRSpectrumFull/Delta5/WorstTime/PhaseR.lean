/-
  WorstTime/PhaseR: hierarchical phase certificates (queue holes).

  As `RunR` for zones.  A hole token `3` consumes the next box `(lo, hi)` of a queue and requires it to equal the
  current box; the hole is then covered by an external fact (`Cov`).  `Cov d p` (for a box `p = (lo, hi)`): level 0
  is a chunk (`ChunkOKP`); level `d+1` is a lower level or a stream checked by `goQP` whose holes are covered at
  level `d`.  `TopCovP` is the root.
-/
import LRSpectrumFull.Delta5.WorstTime.PhaseH

open LonelyTime

namespace Delta5.WorstTime.Phase

abbrev QP := Option (List ℕ × List (List ℕ × List ℕ))

def stepQP (h : PCfgH) (F : List ℕ → List ℕ → List ℕ → List (List ℕ × List ℕ) → QP)
    (lo hi : List ℕ) (s : List ℕ) (Q : List (List ℕ × List ℕ)) : QP :=
  match s with
  | 0 :: s' => if skipOKH h lo hi then some (s', Q) else none
  | 1 :: j :: vp :: vq :: s' => if leafOK h.c lo hi j vp vq then some (s', Q) else none
  | 2 :: k :: mid :: s' =>
    if k < 2 * h.c.NF then
      match F lo (setN hi k mid) s' Q with
      | none => none
      | some (s1, Q1) => F (setN lo k mid) hi s1 Q1
    else none
  | 3 :: s' =>
    match Q with
    | p :: Q' => if decide (p.1 = lo) && decide (p.2 = hi) then some (s', Q') else none
    | [] => none
  | _ => none

def goQP (h : PCfgH) (fuel : ℕ) : List ℕ → List ℕ → List ℕ → List (List ℕ × List ℕ) → QP :=
  Nat.rec (motive := fun _ => List ℕ → List ℕ → List ℕ → List (List ℕ × List ℕ) → QP)
    (fun _ _ _ _ => none) (fun _ F => stepQP h F) fuel

def topCheckQP (h : PCfgH) (fuel : ℕ) (lo hi : List ℕ) (HL : List (List ℕ × List ℕ)) (cert : List ℕ) : Bool :=
  match goQP h fuel lo hi cert HL with
  | some ([], _) => true
  | _ => false

def subCheckP (h : PCfgH) (fuel : ℕ) (lo hi : List ℕ) (HL : List (List ℕ × List ℕ)) (cert : List ℕ) : Bool :=
  topCheckQP h fuel lo hi HL cert

def AllPP (P : List ℕ × List ℕ → Prop) : List (List ℕ × List ℕ) → Prop :=
  List.rec True (fun p _ ih => P p ∧ ih)

theorem allPP_nil (P : List ℕ × List ℕ → Prop) : AllPP P [] := trivial

theorem allPP_cons (P : List ℕ × List ℕ → Prop) (p : List ℕ × List ℕ) (tl : List (List ℕ × List ℕ))
    (hp : P p) (htl : AllPP P tl) : AllPP P (p :: tl) := ⟨hp, htl⟩

theorem allPP_mem (P : List ℕ × List ℕ → Prop) :
    ∀ (HL : List (List ℕ × List ℕ)), AllPP P HL → ∀ p ∈ HL, P p := by
  intro HL
  induction HL with
  | nil => intro _ p hp; simp at hp
  | cons p0 HL ih =>
    intro hh p hp
    rcases List.mem_cons.1 hp with rfl | hp
    · exact hh.1
    · exact ih hh.2 p hp

def Cov (h : PCfgH) (fuel : ℕ) : ℕ → List ℕ × List ℕ → Prop
  | 0, p => ChunkOKP h fuel p.1 p.2
  | d + 1, p => Cov h fuel d p ∨
      ∃ (s : List ℕ) (HL : List (List ℕ × List ℕ)), subCheckP h fuel p.1 p.2 HL s = true ∧
        AllPP (Cov h fuel d) HL

theorem cov_of_sub (h : PCfgH) (fuel d : ℕ) (lo hi : List ℕ) (s : List ℕ) (HL : List (List ℕ × List ℕ))
    (hc : subCheckP h fuel lo hi HL s = true) (hall : AllPP (Cov h fuel d) HL) :
    Cov h fuel (d + 1) (lo, hi) :=
  Or.inr ⟨s, HL, hc, hall⟩

theorem cov_up (h : PCfgH) (fuel e : ℕ) (p : List ℕ × List ℕ) (hp : Cov h fuel e p) :
    ∀ k : ℕ, Cov h fuel (e + k) p := by
  intro k
  induction k with
  | zero => simpa using hp
  | succ k ih => exact Or.inl ih

def TopCovP (h : PCfgH) (fuel L : ℕ) (lo hi : List ℕ) : Prop :=
  ∃ (s : List ℕ) (HL : List (List ℕ × List ℕ)), topCheckQP h fuel lo hi HL s = true ∧
    AllPP (Cov h fuel L) HL

theorem top_cov (h : PCfgH) (fuel L : ℕ) (lo hi : List ℕ) (s : List ℕ) (HL : List (List ℕ × List ℕ))
    (hc : topCheckQP h fuel lo hi HL s = true) (hall : AllPP (Cov h fuel L) HL) : TopCovP h fuel L lo hi :=
  ⟨s, HL, hc, hall⟩

section SoundQP
variable (h : PCfgH) (hD : 0 < h.c.D) (hM : 0 < h.c.M) (hNF : h.c.NF = 3)

/-- A box is sound: every point of it satisfying the side conditions has the conclusion. -/
def SoundBox (p : List ℕ × List ℕ) : Prop :=
  p.1.length = 2 * h.c.NF → p.2.length = 2 * h.c.NF →
    ∀ ρ X : ℕ → ℝ, Dom h ρ → InBox h.c p.1 p.2 ρ X → Concl h.c ρ X

def GoodFP (F : List ℕ → List ℕ → List ℕ → List (List ℕ × List ℕ) → QP) : Prop :=
  ∀ lo hi s Q r Q', lo.length = 2 * h.c.NF → hi.length = 2 * h.c.NF → F lo hi s Q = some (r, Q') →
    (∀ x ∈ Q', x ∈ Q) ∧ ((∀ x ∈ Q, SoundBox h x) →
      ∀ ρ X : ℕ → ℝ, Dom h ρ → InBox h.c lo hi ρ X → Concl h.c ρ X)

include hD hM hNF

theorem stepQP_good (F : List ℕ → List ℕ → List ℕ → List (List ℕ × List ℕ) → QP) (hF : GoodFP h F) :
    GoodFP h (stepQP h F) := by
  intro lo hi s Q r Q' hlo hhi hs
  unfold stepQP at hs
  split at hs
  · rename_i s'
    split at hs
    · rename_i hk
      have hq : Q' = Q := by simpa using (Prod.mk.inj (Option.some.inj hs)).2.symm
      subst hq
      refine ⟨fun x hx => hx, fun _ ρ X hd hb => ?_⟩
      rw [skipOKH_false h hNF hM hd hb] at hk
      exact absurd hk (by simp)
    · simp at hs
  · rename_i j vp vq s'
    split at hs
    · rename_i hl
      have hq : Q' = Q := by simpa using (Prod.mk.inj (Option.some.inj hs)).2.symm
      subst hq
      exact ⟨fun x hx => hx, fun _ ρ X hd hb => leafOK_sound h.c hD hM hl hb⟩
    · simp at hs
  · rename_i k mid s'
    split at hs
    · rename_i hk
      split at hs
      · simp at hs
      · rename_i s1 Q1 hs1
        obtain ⟨hsub1, hhit1⟩ := hF _ _ _ _ _ _ hlo (by rw [length_setN]; exact hhi) hs1
        obtain ⟨hsub2, hhit2⟩ := hF _ _ _ _ _ _ (by rw [length_setN]; exact hlo) hhi hs
        refine ⟨fun x hx => hsub1 x (hsub2 x hx), fun hQ ρ X hd hb => ?_⟩
        rcases InBox.bisect hb hlo hhi hk mid with hb' | hb'
        · exact hhit1 hQ ρ X hd hb'
        · exact hhit2 (fun x hx => hQ x (hsub1 x hx)) ρ X hd hb'
    · simp at hs
  · rename_i s'
    split at hs
    · rename_i p Q0
      split at hs
      · rename_i hh
        have hq : Q' = Q0 := by simpa using (Prod.mk.inj (Option.some.inj hs)).2.symm
        subst hq
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hh
        obtain ⟨e1, e2⟩ := hh
        refine ⟨fun x hx => List.mem_cons_of_mem _ hx, fun hQ ρ X hd hb => ?_⟩
        have := hQ p (List.mem_cons_self) (by rw [e1]; exact hlo) (by rw [e2]; exact hhi) ρ X hd
        rw [e1, e2] at this
        exact this hb
      · simp at hs
    · simp at hs
  · simp at hs

theorem goQP_good (fuel : ℕ) : GoodFP h (goQP h fuel) := by
  induction fuel with
  | zero => intro lo hi s Q r Q' _ _ hh; simp [goQP] at hh
  | succ k ih => exact stepQP_good h hD hM hNF (goQP h k) ih

theorem cov_sound (fuel : ℕ) : ∀ (d : ℕ) (p : List ℕ × List ℕ), Cov h fuel d p → SoundBox h p := by
  intro d
  induction d with
  | zero =>
    intro p hp hlo hhi
    exact chunkP_sound h hD hM hNF fuel p.1 p.2 hp hlo hhi
  | succ d ih =>
    intro p hp hlo hhi ρ X hd hb
    rcases hp with hp | ⟨s, HL, hc, hall⟩
    · exact ih p hp hlo hhi ρ X hd hb
    · unfold subCheckP topCheckQP at hc
      split at hc
      · rename_i Q0 hsome
        obtain ⟨_, hhit⟩ := goQP_good h hD hM hNF fuel _ _ _ _ _ _ hlo hhi hsome
        exact hhit (fun x hx => ih x (allPP_mem _ HL hall x hx)) ρ X hd hb
      · simp at hc

/-- Soundness of the hierarchical certificate. -/
theorem topP_sound_R (fuel L : ℕ) (lo hi : List ℕ) (hlo : lo.length = 2 * h.c.NF)
    (hhi : hi.length = 2 * h.c.NF) (hT : TopCovP h fuel L lo hi) :
    ∀ ρ X : ℕ → ℝ, Dom h ρ → InBox h.c lo hi ρ X → Concl h.c ρ X := by
  obtain ⟨s, HL, hc, hh⟩ := hT
  unfold topCheckQP at hc
  split at hc
  · rename_i Q0 hsome
    obtain ⟨_, hhit⟩ := goQP_good h hD hM hNF fuel _ _ _ _ _ _ hlo hhi hsome
    exact hhit (fun x hx => cov_sound h hD hM hNF fuel L x (allPP_mem _ HL hh x hx))
  · simp at hc

end SoundQP

end Delta5.WorstTime.Phase
