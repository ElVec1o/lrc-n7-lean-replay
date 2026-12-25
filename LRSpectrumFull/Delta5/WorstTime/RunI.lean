/-
  WorstTime/RunI: the zone interpreter of `RunH` with INDEXED holes.

  Same as `RunH`, but a hole token is `2 k`: the current matrix `M` is accepted when the `k`-th matrix of the
  public hole list `HL` is weaker than `M`.  This replaces the scan over the whole list by one lookup (a pure
  efficiency change: the soundness argument is the one of `RunH`).  `chunkCheck`, `ChunkOK`, `HolesOK`
  are reused unchanged from `RunH`; only the top-level interpreter differs.
-/
import LRSpectrumFull.Delta5.WorstTime.RunH

open LonelyTime

namespace Delta5.WorstTime.Zone

def holeOKI (n : ℕ) (HL : List (List Bd)) (k : ℕ) (M : List Bd) : Bool :=
  match HL[k]? with
  | some M' => weakerM n M' M
  | none => false

def stepI (pr : Params) (HL : List (List Bd)) (F : List Bd → List ℕ → Option (List ℕ)) (M : List Bd)
    (s : List ℕ) : Option (List ℕ) :=
  match s with
  | 0 :: s' => if emptyB pr.n M then some s' else none
  | 1 :: s' =>
    match s'.drop pr.n with
    | f :: s2 =>
      if (s'.take pr.n).headD 0 < pr.rounds then
        facetLoopH pr HL F (s'.take pr.n) (pairsOf (s2.take (2 * f))) M (s2.drop (2 * f))
      else none
    | [] => none
  | 2 :: k :: s' => if holeOKI pr.n HL k M then some s' else none
  | _ => none

def goI (pr : Params) (HL : List (List Bd)) (fuel : ℕ) : List Bd → List ℕ → Option (List ℕ) :=
  Nat.rec (motive := fun _ => List Bd → List ℕ → Option (List ℕ)) (fun _ _ => none)
    (fun _ F => stepI pr HL F) fuel

def topCheckI (pr : Params) (fuel : ℕ) (HL : List (List Bd)) (cert : List ℕ) : Bool :=
  match goI pr HL fuel (regM pr.n pr.reg) cert with
  | some [] => true
  | _ => false

def TopHolesOKI (pr : Params) (fuel : ℕ) : Prop :=
  ∃ (s : List ℕ) (HL : List (List Bd)), topCheckI pr fuel HL s = true ∧ HolesOK pr fuel HL

section SoundI
variable (pr : Params) (hok : pr.Ok) (z : ℕ → ℝ) (hpos : ∀ a < pr.n, 0 < z a) (hz0 : z 0 = 1)
  (HL : List (List Bd)) (hHL : ∀ M' ∈ HL, Valid pr.n z M' → Hit pr z)

include hok hpos hz0 hHL

theorem stepI_sound (F : List Bd → List ℕ → Option (List ℕ))
    (hF : ∀ M s r, F M s = some r → Valid pr.n z M → Hit pr z) :
    ∀ (M : List Bd) (s r : List ℕ), stepI pr HL F M s = some r → Valid pr.n z M → Hit pr z := by
  intro M s r h hV
  unfold stepI at h
  split at h
  · rename_i s'
    split at h
    · rename_i he
      exact absurd (emptyB_sound hV hpos he) id
    · simp at h
  · rename_i s'
    split at h
    · rename_i f s2 hdrop
      split at h
      · rename_i hr
        exact facetLoopH_sound pr hok z hpos hz0 HL hHL F hF _ hr _ M _ r h hV
      · simp at h
    · simp at h
  · rename_i k s'
    split at h
    · rename_i hh
      unfold holeOKI at hh
      split at hh
      · rename_i M' hget
        exact hHL M' (List.mem_of_getElem? hget) (weakerM_valid hpos hV hh)
      · simp at hh
    · simp at h
  · simp at h

theorem goI_sound (fuel : ℕ) :
    ∀ (M : List Bd) (s r : List ℕ), goI pr HL fuel M s = some r → Valid pr.n z M → Hit pr z := by
  induction fuel with
  | zero => intro M s r h; simp [goI] at h
  | succ k ih =>
    intro M s r h hV
    exact stepI_sound pr hok z hpos hz0 HL hHL (goI pr HL k) ih M s r h hV

end SoundI

theorem check_sound_I (pr : Params) (hok : pr.Ok) (fuel : ℕ) (hT : TopHolesOKI pr fuel)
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
  unfold topCheckI at hc
  split at hc
  · rename_i hsome
    have hV : Valid pr.n (extZ pr.d z) (regM pr.n pr.reg) := regM_valid pr.reg hreg
    obtain ⟨t, h0, h1, h2, h3⟩ := goI_sound pr hok (extZ pr.d z) hpos hz0 HL hHL fuel _ _ _ hsome hV
    refine ⟨t, h0, h1, h2, fun i => ?_⟩
    have := h3 (i.1 + 1) (by omega) (by unfold Params.n; omega)
    have e : extZ pr.d z (i.1 + 1) = z i := by
      unfold extZ
      simp
    rwa [e] at this
  · simp at hc

end Delta5.WorstTime.Zone
