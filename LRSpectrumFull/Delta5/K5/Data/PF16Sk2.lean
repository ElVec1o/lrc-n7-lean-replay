import LRSpectrumFull.Delta5.K5.Assembly
import LRSpectrumFull.Delta5.K5.Data.PFSkel

/-!
# K5.Data.PF16Sk2: sequential skeleton walker (LEAN_PF16, 2026-12-26)

`skGo` of `PFSkel` looks chunk nodes up by index (`getI lems i`, linear); with 12,211 chunk nodes the kernel run of the
`[16,32]` skeleton blew past 8 GB.  `skGo2` consumes the chunk node list sequentially: token `6 _` means "this node equals
the head of the remaining chunk list".  Proved sound, standard axioms.
-/

open CoveringAtInfinity

namespace Delta5.Plan.K5

open Delta5.N7K4 (Hit)

def skGo2 : ℕ → Node → List ℕ → List Node → Option (List ℕ × List Node)
  | 0, _, _, _ => none
  | n + 1, b, toks, rem =>
    match toks with
    | 0 :: a :: r =>
      match splitN b a with
      | some (L, R) => match skGo2 n L r rem with
                       | some (r2, rem2) => skGo2 n R r2 rem2
                       | none => none
      | none => none
    | 1 :: r =>
      match b.c1 with
      | none => match skGo2 n { b with c1 := some (qdbl b.c0) } r rem with
                | some (r2, rem2) => skGo2 n { b with c0 := qdbl b.c0 } r2 rem2
                | none => none
      | some _ => none
    | 6 :: _ :: r =>
      match rem with
      | b' :: rem' => cond (decide (b' = b)) (some (r, rem')) none
      | [] => none
    | _ => none

def skChk2 (lems : List Node) (b : Node) (toks : List ℕ) : Bool :=
  match skGo2 64 b toks lems with
  | some ([], []) => true
  | _ => false

theorem skGo2_sound : ∀ (n : ℕ) (b : Node) (toks : List ℕ) (rem : List Node) (r : List ℕ) (rem' : List Node),
    WfNode b → (∀ x ∈ rem, NodeSem x) → skGo2 n b toks rem = some (r, rem') →
    NodeSem b ∧ ∀ x ∈ rem', x ∈ rem := by
  intro n
  induction n with
  | zero => intro b toks rem r rem' _ _ h; simp [skGo2] at h
  | succ n ih =>
    intro b toks rem r rem' hb hrem h
    rcases toks with _ | ⟨t, toks⟩
    · simp [skGo2] at h
    rcases t with _ | _ | _ | _ | _ | _ | _ | t
    · rcases toks with _ | ⟨a, toks⟩
      · simp [skGo2] at h
      simp only [skGo2] at h
      cases hs : splitN b a with
      | none => simp [hs] at h
      | some LR =>
        obtain ⟨L, R⟩ := LR
        simp only [hs] at h
        cases hl' : skGo2 n L toks rem with
        | none => simp [hl'] at h
        | some p =>
          obtain ⟨r2, rem2⟩ := p
          simp only [hl'] at h
          obtain ⟨wL, wR, hsem⟩ := splitN_sound b a L R hb hs
          obtain ⟨sL, mL⟩ := ih L toks rem r2 rem2 wL hrem hl'
          obtain ⟨sR, mR⟩ := ih R r2 rem2 r rem' wR (fun x hx => hrem x (mL x hx)) h
          exact ⟨hsem sL sR, fun x hx => mL x (mR x hx)⟩
    · simp only [skGo2] at h
      cases hc1 : b.c1 with
      | some c => simp [hc1] at h
      | none =>
        simp only [hc1] at h
        cases hl' : skGo2 n { b with c1 := some (qdbl b.c0) } toks rem with
        | none => simp [hl'] at h
        | some p =>
          obtain ⟨r2, rem2⟩ := p
          simp only [hl'] at h
          obtain ⟨wL, wR, hsem⟩ := usplit_sound b hb hc1
          obtain ⟨sL, mL⟩ := ih _ toks rem r2 rem2 wL hrem hl'
          obtain ⟨sR, mR⟩ := ih _ r2 rem2 r rem' wR (fun x hx => hrem x (mL x hx)) (by simpa [hc1] using h)
          exact ⟨hsem sL sR, fun x hx => mL x (mR x hx)⟩
    · simp [skGo2] at h
    · simp [skGo2] at h
    · simp [skGo2] at h
    · simp [skGo2] at h
    · rcases toks with _ | ⟨i, toks⟩
      · simp [skGo2] at h
      cases rem with
      | nil => simp [skGo2] at h
      | cons b' rem1 =>
        by_cases hq : b' = b
        · subst hq
          simp only [skGo2, decide_true, cond_true, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨-, rfl⟩ := h
          exact ⟨hrem _ (List.mem_cons_self ..), fun x hx => List.mem_cons_of_mem _ hx⟩
        · simp [skGo2, hq] at h
    · simp [skGo2] at h

theorem skChk2_sound (lems : List Node) (hl : ∀ b ∈ lems, NodeSem b) (b : Node) (toks : List ℕ) (hb : WfNode b)
    (h : skChk2 lems b toks = true) : NodeSem b := by
  unfold skChk2 at h
  cases hg : skGo2 64 b toks lems with
  | none => simp [hg] at h
  | some p =>
    obtain ⟨r, rem'⟩ := p
    exact (skGo2_sound 64 b toks lems r rem' hb hl hg).1

/-- `K5Slab 16 32` from `NodeSem` of the chunk nodes and the sequential skeleton check -/
theorem slab1632_of_chunks2 (lems : List Node) (skel : List ℕ) (hl : ∀ b ∈ lems, NodeSem b)
    (hsk : skChk2 lems root1632 skel = true) : K5Slab 16 32 :=
  slab1632_of_root (skChk2_sound lems hl root1632 skel wf_root1632 hsk)

end Delta5.Plan.K5

#print axioms Delta5.Plan.K5.skGo2_sound
#print axioms Delta5.Plan.K5.slab1632_of_chunks2
