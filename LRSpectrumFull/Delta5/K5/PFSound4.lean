import LRSpectrumFull.Delta5.K5.PFSound3

/-!
# K5.PFSound4: soundness of the phase-frame walker and the slab `z_3 ≥ 32` (LEAN_K5B, 2026-12-26)

`pfChk_sound`: an accepted token stream on a well-formed node proves `NodeSem` of the node, given the
statements `StD 9 4 l` of the table and `XBoxSem` of the X boxes (with positive denominators).
`slabInf_of_PF2`: `K5SlabInf 32` from one accepted certificate on `root32`.
-/

open CoveringAtInfinity

namespace Delta5.Plan.K5

open Delta5.N7K4 (Hit)

theorem getI_mem {α : Type} : ∀ {l : List α} {n : ℕ} {a : α}, getI l n = some a → a ∈ l
  | [], _, _, h => by simp [getI] at h
  | x :: l, 0, a, h => by simp [getI] at h; simp [h]
  | x :: l, n + 1, a, h => List.mem_cons_of_mem _ (getI_mem (by simpa [getI] using h))

theorem splitN_sound (b : Node) (a : ℕ) (L R : Node) (hb : WfNode b) (h : splitN b a = some (L, R)) :
    WfNode L ∧ WfNode R ∧ (NodeSem L → NodeSem R → NodeSem b) := by
  rcases a with _ | _ | _ | a
  · simp only [splitN, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨⟨hb.1, wfQ_qmid _ _ hb.1 hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.1, hb.2.2.2.2.2⟩,
      ⟨wfQ_qmid _ _ hb.1 hb.2.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.1, hb.2.2.2.2.2⟩, ?_⟩
    intro hL hR u hin
    obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13⟩ := hin
    by_cases hc : u 1 ≤ qv (qmid b.l1 b.h1)
    · exact hL u ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, hc, a10, a11, a12, a13⟩
    · exact hR u ⟨a0, a1, a2, a3, a4, a5, a6, a7, by simpa using (not_le.1 hc), a9, a10, a11, a12, a13⟩
  · simp only [splitN, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨⟨hb.1, hb.2.1, hb.2.2.1, wfQ_qmid _ _ hb.2.2.1 hb.2.2.2.1, hb.2.2.2.2.1, hb.2.2.2.2.2⟩,
      ⟨hb.1, hb.2.1, wfQ_qmid _ _ hb.2.2.1 hb.2.2.2.1, hb.2.2.2.1, hb.2.2.2.2.1, hb.2.2.2.2.2⟩, ?_⟩
    intro hL hR u hin
    obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13⟩ := hin
    by_cases hc : u 2 ≤ qv (qmid b.l2 b.h2)
    · exact hL u ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, hc, a12, a13⟩
    · exact hR u ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, (not_le.1 hc).le, a11, a12, a13⟩
  · cases hc1 : b.c1 with
    | none => simp [splitN, hc1] at h
    | some c1 =>
      simp only [splitN, hc1, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have w1 : WfQ c1 := hb.2.2.2.2.2 c1 hc1
      have wm := wfQ_qmid b.c0 c1 hb.2.2.2.2.1 w1
      refine ⟨⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.1, fun c hc => ?_⟩,
        ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, wm, fun c hc => by simp only [Option.some.injEq] at hc; subst hc; exact w1⟩, ?_⟩
      · simp only [Option.some.injEq] at hc; subst hc; exact wm
      intro hL hR u hin
      obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13⟩ := hin
      by_cases hc : u 3 ≤ qv (qmid b.c0 c1)
      · refine hL u ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, fun c hc' => ?_⟩
        simp only [Option.some.injEq] at hc'; subst hc'; exact hc
      · exact hR u ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, (not_le.1 hc).le, fun c hc' => by simp only [Option.some.injEq] at hc'; subst hc'; exact a13 c1 hc1⟩
  · simp [splitN] at h

theorem usplit_sound (b : Node) (hb : WfNode b) (hc1 : b.c1 = none) :
    WfNode { b with c1 := some (qdbl b.c0) } ∧ WfNode { b with c0 := qdbl b.c0 } ∧
      (NodeSem { b with c1 := some (qdbl b.c0) } → NodeSem { b with c0 := qdbl b.c0 } → NodeSem b) := by
  have wm := wfQ_qdbl b.c0 hb.2.2.2.2.1
  refine ⟨⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.1, fun c hc => ?_⟩,
    ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, wm, fun c hc => hb.2.2.2.2.2 c hc⟩, ?_⟩
  · simp only [Option.some.injEq] at hc; subst hc; exact wm
  intro hL hR u hin
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13⟩ := hin
  by_cases hc : u 3 ≤ qv (qdbl b.c0)
  · refine hL u ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, fun c hc' => ?_⟩
    simp only [Option.some.injEq] at hc'; subst hc'; exact hc
  · exact hR u ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, (not_le.1 hc).le, a13⟩

theorem E_sound (b : Node) (hb : WfNode b) (h : (qlt b.h2 b.l1 || (b.s1 && qle b.h2 b.l1)) = true) : NodeSem b := by
  intro u hin
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13⟩ := hin
  exfalso
  simp only [Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with h | ⟨hs, h⟩
  · have := qlt_sound hb.2.2.2.1 hb.1 h
    split_ifs at a8 <;> linarith
  · have := qle_sound hb.2.2.2.1 hb.1 h
    rw [hs] at a8
    simp only [if_true] at a8
    linarith

theorem X_sound (b : Node) (x : XBox) (hb : WfNode b) (hx : WfX x) (hX : XBoxSem x) (h : inBox b x = true) :
    NodeSem b := by
  intro u hin
  unfold inBox at h
  cases hc1 : b.c1 with
  | none => simp [hc1] at h
  | some c1 =>
    simp only [hc1, Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
    obtain ⟨w1, w2, w3, w4, w5, w6⟩ := hx
    obtain ⟨hl1, hh1, hl2, hh2, hc0, hcc⟩ := hb
    have sl := inNode_slow hin
    obtain ⟨s1, s2, s3, s4⟩ := sl
    obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, -, -, -, -, a12, a13⟩ := hin
    have w6' := hcc c1 hc1
    exact hX u a0 a1 a2 a3 a4 a5 a6 a7 (le_trans (qle_sound w1 hl1 h1) s1)
      (le_trans s2 (qle_sound hh1 w2 h2)) (le_trans (qle_sound w3 hl2 h3) s3)
      (le_trans s4 (qle_sound hh2 w4 h4)) (le_trans (qle_sound w5 hc0 h5) a12)
      (le_trans (a13 c1 hc1) (qle_sound w6' w6 h6))

/-- soundness of the walker -/
theorem pfGo_sound (tbl : List (List Entry)) (xs : List XBox) (ht : ∀ l ∈ tbl, StD 9 4 l)
    (hx : ∀ x ∈ xs, WfX x ∧ XBoxSem x) :
    ∀ (n : ℕ) (b : Node) (toks r : List ℕ), WfNode b → pfGo tbl xs n b toks = some r → NodeSem b := by
  intro n
  induction n with
  | zero => intro b toks r _ h; simp [pfGo] at h
  | succ n ih =>
    intro b toks r hb h
    rcases toks with _ | ⟨t, toks⟩
    · simp [pfGo] at h
    rcases t with _ | _ | _ | _ | _ | _ | t
    · -- split
      rcases toks with _ | ⟨a, toks⟩
      · simp [pfGo] at h
      simp only [pfGo] at h
      cases hs : splitN b a with
      | none => simp [hs] at h
      | some LR =>
        obtain ⟨L, R⟩ := LR
        simp only [hs] at h
        cases hl : pfGo tbl xs n L toks with
        | none => simp [hl] at h
        | some r2 =>
          simp only [hl] at h
          obtain ⟨wL, wR, hsem⟩ := splitN_sound b a L R hb hs
          exact hsem (ih L toks r2 wL hl) (ih R r2 r wR h)
    · -- U-split
      simp only [pfGo] at h
      cases hc1 : b.c1 with
      | some c => simp [hc1] at h
      | none =>
        simp only [hc1] at h
        cases hl : pfGo tbl xs n { b with c1 := some (qdbl b.c0) } toks with
        | none => simp [hl] at h
        | some r2 =>
          simp only [hl] at h
          obtain ⟨wL, wR, hsem⟩ := usplit_sound b hb hc1
          exact hsem (ih _ toks r2 wL hl) (ih _ r2 r wR (by simpa [hc1] using h))
    · -- cell
      rcases toks with _ | ⟨li, toks⟩
      · simp [pfGo] at h
      rcases toks with _ | ⟨rb, toks⟩
      · simp [pfGo] at h
      rcases toks with _ | ⟨s, toks⟩
      · simp [pfGo] at h
      simp only [pfGo] at h
      cases hc1 : b.c1 with
      | none => simp [hc1] at h
      | some c1 =>
        cases hg : getI tbl li with
        | none => simp [hc1, hg] at h
        | some l =>
          simp only [hc1, hg] at h
          cases hb' : l.all (cellE b c1 (Nat.beq rb 1) (zz s)) with
          | false => simp [hb'] at h
          | true =>
            exact cell_sound b c1 l _ _ hb (ht l (getI_mem hg)) hc1 hb'
    · -- ray
      rcases toks with _ | ⟨li, toks⟩
      · simp [pfGo] at h
      rcases toks with _ | ⟨rb, toks⟩
      · simp [pfGo] at h
      rcases toks with _ | ⟨tn, toks⟩
      · simp [pfGo] at h
      rcases toks with _ | ⟨td, toks⟩
      · simp [pfGo] at h
      simp only [pfGo] at h
      cases hc1 : b.c1 with
      | some c1 => simp [hc1] at h
      | none =>
        cases hg : getI tbl li with
        | none => simp [hc1, hg] at h
        | some l =>
          simp only [hc1, hg] at h
          cases hb' : (Nat.blt 0 td && l.all (rayE b (Nat.beq rb 1) tn td)) with
          | false => simp [hb'] at h
          | true =>
            simp only [Bool.and_eq_true, Nat.blt_eq] at hb'
            exact ray_sound b l _ tn td hb (ht l (getI_mem hg)) hc1 hb'.1 hb'.2
    · -- E
      simp only [pfGo] at h
      cases hc : (qlt b.h2 b.l1 || (b.s1 && qle b.h2 b.l1)) with
      | false => simp [hc] at h
      | true => exact E_sound b hb hc
    · -- X
      rcases toks with _ | ⟨bi, toks⟩
      · simp [pfGo] at h
      simp only [pfGo] at h
      cases hg : getI xs bi with
      | none => simp [hg] at h
      | some x =>
        simp only [hg] at h
        cases hb' : inBox b x with
        | false => simp [hb'] at h
        | true =>
          have := hx x (getI_mem hg)
          exact X_sound b x hb this.1 this.2 hb'
    · simp [pfGo] at h

theorem pfChk_sound (tbl : List (List Entry)) (xs : List XBox) (ht : ∀ l ∈ tbl, StD 9 4 l)
    (hx : ∀ x ∈ xs, WfX x ∧ XBoxSem x) (b : Node) (toks : List ℕ) (hb : WfNode b)
    (h : pfChk tbl xs b toks = true) : NodeSem b := by
  unfold pfChk at h
  cases hg : pfGo tbl xs 64 b toks with
  | none => simp [hg] at h
  | some r => exact pfGo_sound tbl xs ht hx 64 b toks r hb hg

/-- the corrected statement of `PFSoundStmt` (with well-formedness) -/
def PFSound2 : Prop :=
  ∀ (tbl : List (List Entry)) (xs : List XBox) (b : Node) (toks : List ℕ),
    (∀ l ∈ tbl, StD 9 4 l) → (∀ x ∈ xs, WfX x ∧ XBoxSem x) → WfNode b → pfChk tbl xs b toks = true → NodeSem b

theorem pfSound2 : PFSound2 := fun tbl xs b toks ht hx hb h => pfChk_sound tbl xs ht hx b toks hb h

theorem wf_root32 : WfNode root32 := by
  refine ⟨by simp [WfQ, root32], by simp [WfQ, root32], by simp [WfQ, root32], by simp [WfQ, root32], by simp [WfQ, root32], fun c hc => by simp [root32] at hc⟩

/-- **`z_3 ≥ 32` from one accepted certificate.** -/
theorem slabInf_of_PF2 (tbl : List (List Entry)) (xs : List XBox) (toks : List ℕ)
    (ht : ∀ l ∈ tbl, StD 9 4 l) (hx : ∀ x ∈ xs, WfX x ∧ XBoxSem x) (hc : pfChk tbl xs root32 toks = true) :
    K5SlabInf 32 :=
  slabInf_of_root (pfChk_sound tbl xs ht hx root32 toks wf_root32 hc)

end Delta5.Plan.K5

#print axioms Delta5.Plan.K5.slabInf_of_PF2
