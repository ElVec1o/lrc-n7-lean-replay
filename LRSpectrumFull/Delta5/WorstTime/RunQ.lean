/-
  WorstTime/RunQ: the zone interpreter of `RunH` with a QUEUE of holes.

  A hole token `2` consumes the next matrix `M'` of a queue `Q` (the public hole list, in stream order) and
  accepts the current matrix `M` when `M'` is weaker than `M`.  The queue is threaded through the interpreter
  (a pure efficiency change over `RunH`/`RunI`: no random access into a long list; the soundness argument is
  that of `RunH`, with the invariant "the remaining queue is a sub-collection of the public list").
  `chunkCheck`, `ChunkOK`, `HolesOK` are reused from `RunH`.
-/
import LRSpectrumFull.Delta5.WorstTime.RunH

open LonelyTime

namespace Delta5.WorstTime.Zone

abbrev QR := Option (List ℕ × List (List Bd))

def facetLoopQ (pr : Params) (F : List Bd → List ℕ → List (List Bd) → QR) (key : List ℕ) :
    List (ℕ × ℕ) → List Bd → List ℕ → List (List Bd) → QR
  | [], M, s, Q => if (emptyB pr.n M || leafOK pr key M) = true then some (s, Q) else none
  | (i, j) :: fs, M, s, Q =>
    if i < pr.n ∧ j < pr.n then
      match F (addE pr.n M j i ⟨(cellB pr key i j).q, (cellB pr key i j).p, true⟩) s Q with
      | none => none
      | some (s', Q') => facetLoopQ pr F key fs (addE pr.n M i j (cellB pr key i j)) s' Q'
    else none

def stepQ (pr : Params) (F : List Bd → List ℕ → List (List Bd) → QR) (M : List Bd)
    (s : List ℕ) (Q : List (List Bd)) : QR :=
  match s with
  | 0 :: s' => if emptyB pr.n M then some (s', Q) else none
  | 1 :: s' =>
    match s'.drop pr.n with
    | f :: s2 =>
      if (s'.take pr.n).headD 0 < pr.rounds then
        facetLoopQ pr F (s'.take pr.n) (pairsOf (s2.take (2 * f))) M (s2.drop (2 * f)) Q
      else none
    | [] => none
  | 2 :: s' =>
    match Q with
    | M' :: Q' => if weakerM pr.n M' M then some (s', Q') else none
    | [] => none
  | _ => none

def goQ (pr : Params) (fuel : ℕ) : List Bd → List ℕ → List (List Bd) → QR :=
  Nat.rec (motive := fun _ => List Bd → List ℕ → List (List Bd) → QR) (fun _ _ _ => none)
    (fun _ F => stepQ pr F) fuel

def topCheckQ (pr : Params) (fuel : ℕ) (HL : List (List Bd)) (cert : List ℕ) : Bool :=
  match goQ pr fuel (regM pr.n pr.reg) cert HL with
  | some ([], _) => true
  | _ => false

def TopHolesOKQ (pr : Params) (fuel : ℕ) : Prop :=
  ∃ (s : List ℕ) (HL : List (List Bd)), topCheckQ pr fuel HL s = true ∧ HolesOK pr fuel HL

section SoundQ
variable (pr : Params) (hok : pr.Ok) (z : ℕ → ℝ) (hpos : ∀ a < pr.n, 0 < z a) (hz0 : z 0 = 1)

/-- The statement proved for an interpreter `F`: queue elements only shrink, and `Hit` follows. -/
def GoodF (F : List Bd → List ℕ → List (List Bd) → QR) : Prop :=
  ∀ M s Q r Q', F M s Q = some (r, Q') →
    (∀ x ∈ Q', x ∈ Q) ∧ ((∀ x ∈ Q, Valid pr.n z x → Hit pr z) → Valid pr.n z M → Hit pr z)

include hok hpos hz0

theorem facetLoopQ_good (F : List Bd → List ℕ → List (List Bd) → QR) (hF : GoodF pr z F)
    (key : List ℕ) (hkey : key.headD 0 < pr.rounds) :
    ∀ (fs : List (ℕ × ℕ)) (M : List Bd) (s : List ℕ) (Q : List (List Bd)) (r : List ℕ)
      (Q' : List (List Bd)), facetLoopQ pr F key fs M s Q = some (r, Q') →
      (∀ x ∈ Q', x ∈ Q) ∧ ((∀ x ∈ Q, Valid pr.n z x → Hit pr z) → Valid pr.n z M → Hit pr z) := by
  intro fs
  induction fs with
  | nil =>
    intro M s Q r Q' h
    unfold facetLoopQ at h
    split at h
    · rename_i hl
      have hq : Q' = Q := by simpa using (Prod.mk.inj (Option.some.inj h)).2.symm
      subst hq
      refine ⟨fun x hx => hx, fun _ hV => ?_⟩
      rw [Bool.or_eq_true] at hl
      rcases hl with he | hl
      · exact absurd (emptyB_sound hV hpos he) id
      · exact leaf_sound pr hok z hpos hz0 key hkey M hV hl
    · simp at h
  | cons ij fs ih =>
    intro M s Q r Q' h
    obtain ⟨i, j⟩ := ij
    unfold facetLoopQ at h
    split at h
    · rename_i hij
      obtain ⟨hi, hj⟩ := hij
      split at h
      · simp at h
      · rename_i s1 Q1 hFs
        obtain ⟨hsub1, hhit1⟩ := hF _ _ _ _ _ hFs
        obtain ⟨hsub2, hhit2⟩ := ih _ _ _ _ _ h
        refine ⟨fun x hx => hsub1 x (hsub2 x hx), fun hQ hV => ?_⟩
        set L := cellB pr key i j with hL
        have hLq : 0 < L.q := by
          unfold cellB at hL
          split at hL
          · rw [hL]; simp only; have := hok.2.2.1; have : 0 < pr.D * key.getD j 0 + pr.P := by have := hok.1; omega
            exact Nat.mul_pos hok.2.2.1 this
          · rw [hL]; simp only; have := hok.1; omega
        have hLp : 0 < L.p := by
          unfold cellB at hL
          split at hL
          · rw [hL]; simp only
            have hh : 0 < pr.hn := by
              obtain ⟨hP, h2P, hhd, hrounds, hH1, hH2⟩ := hok
              have : 0 < pr.hd * (pr.D * (pr.rounds - 1) + pr.P) := Nat.mul_pos hhd (by omega)
              rcases Nat.eq_zero_or_pos pr.hn with h0 | h0
              · rw [h0] at hH1; omega
              · exact h0
            exact Nat.mul_pos hh (by have := hok.1; have := hok.2.1; omega)
          · rw [hL]; simp only
            have := hok.1; have := hok.2.1
            have : pr.D * (key.getD i 0 + 1) ≥ pr.D := by nlinarith
            omega
        by_cases hlt : z j * L.p < L.q * z i
        · refine hhit1 hQ (addE_valid hj hi hV ?_)
          right
          refine ⟨by simpa using hLp, fun hs => by simp at hs, fun _ => ?_⟩
          simpa using hlt
        · push Not at hlt
          refine hhit2 (fun x hx Vx => hQ x (hsub1 x hx) Vx) (addE_valid hi hj hV ?_)
          right
          refine ⟨hLq, fun _ => ?_, fun hs => absurd (hs.symm.trans (cellB_s pr key i j)) (by decide)⟩
          linarith
    · simp at h

theorem stepQ_good (F : List Bd → List ℕ → List (List Bd) → QR) (hF : GoodF pr z F) :
    GoodF pr z (stepQ pr F) := by
  intro M s Q r Q' h
  unfold stepQ at h
  split at h
  · rename_i s'
    split at h
    · rename_i he
      have hq : Q' = Q := by simpa using (Prod.mk.inj (Option.some.inj h)).2.symm
      subst hq
      exact ⟨fun x hx => hx, fun _ hV => absurd (emptyB_sound hV hpos he) id⟩
    · simp at h
  · rename_i s'
    split at h
    · rename_i f s2 hdrop
      split at h
      · rename_i hr
        exact facetLoopQ_good pr hok z hpos hz0 F hF _ hr _ M _ Q r Q' h
      · simp at h
    · simp at h
  · rename_i s'
    split at h
    · rename_i M' Q0
      split at h
      · rename_i hw
        have hq : Q' = Q0 := by simpa using (Prod.mk.inj (Option.some.inj h)).2.symm
        subst hq
        refine ⟨fun x hx => List.mem_cons_of_mem _ hx, fun hQ hV => ?_⟩
        exact hQ M' (List.mem_cons_self) (weakerM_valid hpos hV hw)
      · simp at h
    · simp at h
  · simp at h

theorem goQ_good (fuel : ℕ) : GoodF pr z (goQ pr fuel) := by
  induction fuel with
  | zero => intro M s Q r Q' h; simp [goQ] at h
  | succ k ih => exact stepQ_good pr hok z hpos hz0 (goQ pr k) ih

end SoundQ

theorem check_sound_Q (pr : Params) (hok : pr.Ok) (fuel : ℕ) (hT : TopHolesOKQ pr fuel)
    (z : Fin pr.d → ℝ) (hz : ∀ i, 1 ≤ z i)
    (hreg : ∀ c ∈ pr.reg, c.i < pr.n ∧ c.j < pr.n ∧ 0 < c.q ∧
      extZ pr.d z c.i * c.q ≤ c.p * extZ pr.d z c.j) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ (pr.hn : ℝ) / pr.hd ∧ LonelyAt ((pr.P : ℝ) / pr.D) z t := by
  obtain ⟨s, HL, hc, hh⟩ := hT
  have hpos : ∀ a < pr.n, 0 < extZ pr.d z a := by
    intro a ha
    unfold extZ
    split_ifs with h1 h2
    · norm_num
    · exact lt_of_lt_of_le one_pos (hz ⟨a - 1, h2⟩)
    · norm_num
  have hz0 : extZ pr.d z 0 = 1 := by simp [extZ]
  have hHL : ∀ M' ∈ HL, Valid pr.n (extZ pr.d z) M' → Hit pr (extZ pr.d z) := fun M' hM' hV =>
    chunk_sound pr hok fuel M' (holesOK_mem pr fuel HL hh M' hM') _ hpos hz0 hV
  unfold topCheckQ at hc
  split at hc
  · rename_i Q0 hsome
    have hV : Valid pr.n (extZ pr.d z) (regM pr.n pr.reg) := regM_valid pr.reg hreg
    obtain ⟨_, hhit⟩ := goQ_good pr hok (extZ pr.d z) hpos hz0 fuel _ _ _ _ _ hsome
    obtain ⟨t, h0, h1, h2, h3⟩ := hhit hHL hV
    refine ⟨t, h0, h1, h2, fun i => ?_⟩
    have := h3 (i.1 + 1) (by omega) (by unfold Params.n; omega)
    have e : extZ pr.d z (i.1 + 1) = z i := by
      unfold extZ
      simp
    rwa [e] at this
  · simp at hc

end Delta5.WorstTime.Zone
