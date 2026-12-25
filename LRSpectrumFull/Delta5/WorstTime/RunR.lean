/-
  WorstTime/RunR: hierarchical certificates.

  A certificate tree is cut into pieces so that each kernel evaluation stays small.  `Cov d M` says that the
  matrix `M` (a zone) is covered by a depth-`d` hierarchy: level 0 is a chunk (`ChunkOK`, a certificate subtree
  without holes); level `d+1` is either a lower level, or a certificate stream checked by `goQ` whose holes
  (consumed in order from the queue `HL`) are covered at level `d`.  `TopCov` is the root.
  Soundness is by induction on `d`, with the queue interpreter of `RunQ`.
-/
import LRSpectrumFull.Delta5.WorstTime.RunQ

open LonelyTime

namespace Delta5.WorstTime.Zone

def AllP (P : List Bd → Prop) : List (List Bd) → Prop :=
  List.rec True (fun M _ ih => P M ∧ ih)

theorem allP_nil (P : List Bd → Prop) : AllP P [] := trivial

theorem allP_cons (P : List Bd → Prop) (M : List Bd) (tl : List (List Bd)) (hM : P M) (htl : AllP P tl) :
    AllP P (M :: tl) := ⟨hM, htl⟩

theorem allP_mem (P : List Bd → Prop) : ∀ (HL : List (List Bd)), AllP P HL → ∀ M ∈ HL, P M := by
  intro HL
  induction HL with
  | nil => intro _ M hM; simp at hM
  | cons M0 HL ih =>
    intro h M hM
    rcases List.mem_cons.1 hM with rfl | hM
    · exact h.1
    · exact ih h.2 M hM

def subCheck (pr : Params) (fuel : ℕ) (M : List Bd) (HL : List (List Bd)) (cert : List ℕ) : Bool :=
  match goQ pr fuel M cert HL with
  | some ([], _) => true
  | _ => false

def Cov (pr : Params) (fuel : ℕ) : ℕ → List Bd → Prop
  | 0, M => ChunkOK pr fuel M
  | d + 1, M => Cov pr fuel d M ∨
      ∃ (s : List ℕ) (HL : List (List Bd)), subCheck pr fuel M HL s = true ∧ AllP (Cov pr fuel d) HL

theorem cov_of_sub (pr : Params) (fuel d : ℕ) (M : List Bd) (s : List ℕ) (HL : List (List Bd))
    (hc : subCheck pr fuel M HL s = true) (hall : AllP (Cov pr fuel d) HL) : Cov pr fuel (d + 1) M :=
  Or.inr ⟨s, HL, hc, hall⟩

theorem cov_up (pr : Params) (fuel e : ℕ) (M : List Bd) (h : Cov pr fuel e M) :
    ∀ k : ℕ, Cov pr fuel (e + k) M := by
  intro k
  induction k with
  | zero => simpa using h
  | succ k ih => exact Or.inl ih

def TopCov (pr : Params) (fuel L : ℕ) : Prop :=
  ∃ (s : List ℕ) (HL : List (List Bd)), topCheckQ pr fuel HL s = true ∧ AllP (Cov pr fuel L) HL

theorem top_cov (pr : Params) (fuel L : ℕ) (s : List ℕ) (HL : List (List Bd))
    (hc : topCheckQ pr fuel HL s = true) (hall : AllP (Cov pr fuel L) HL) : TopCov pr fuel L :=
  ⟨s, HL, hc, hall⟩

theorem cov_sound (pr : Params) (hok : pr.Ok) (fuel : ℕ) (z : ℕ → ℝ) (hpos : ∀ a < pr.n, 0 < z a)
    (hz0 : z 0 = 1) : ∀ (d : ℕ) (M : List Bd), Cov pr fuel d M → Valid pr.n z M → Hit pr z := by
  intro d
  induction d with
  | zero => intro M h hV; exact chunk_sound pr hok fuel M h z hpos hz0 hV
  | succ d ih =>
    intro M h hV
    rcases h with h | ⟨s, HL, hc, hall⟩
    · exact ih M h hV
    · unfold subCheck at hc
      split at hc
      · rename_i Q0 hsome
        obtain ⟨_, hhit⟩ := goQ_good pr hok z hpos hz0 fuel _ _ _ _ _ hsome
        exact hhit (fun M' hM' hV' => ih M' (allP_mem _ HL hall M' hM') hV') hV
      · simp at hc

theorem check_sound_R (pr : Params) (hok : pr.Ok) (fuel L : ℕ) (hT : TopCov pr fuel L)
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
    cov_sound pr hok fuel (extZ pr.d z) hpos hz0 L M' (allP_mem _ HL hh M' hM') hV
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
