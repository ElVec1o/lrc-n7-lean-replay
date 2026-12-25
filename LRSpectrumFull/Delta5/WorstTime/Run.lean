/-
  WorstTime/Run: the certificate interpreter `check` and its soundness (`check_sound`).
-/
import LRSpectrumFull.Delta5.WorstTime.Check

open LonelyTime

namespace Delta5.WorstTime.Zone

theorem cellB_s (pr : Params) (key : List ℕ) (i j : ℕ) : (cellB pr key i j).s = false := by
  unfold cellB; split <;> rfl

def pairsOf : List ℕ → List (ℕ × ℕ)
  | i :: j :: l => (i, j) :: pairsOf l
  | _ => []

/-- Facets of the current node, in order; `F` is the interpreter at the lower fuel. -/
def facetLoop (pr : Params) (F : List Bd → List ℕ → Option (List ℕ)) (key : List ℕ) :
    List (ℕ × ℕ) → List Bd → List ℕ → Option (List ℕ)
  | [], M, s => if (emptyB pr.n M || leafOK pr key M) = true then some s else none
  | (i, j) :: fs, M, s =>
    if i < pr.n ∧ j < pr.n then
      match F (addE pr.n M j i ⟨(cellB pr key i j).q, (cellB pr key i j).p, true⟩) s with
      | none => none
      | some s' => facetLoop pr F key fs (addE pr.n M i j (cellB pr key i j)) s'
    else none

def step (pr : Params) (F : List Bd → List ℕ → Option (List ℕ)) (M : List Bd) (s : List ℕ) :
    Option (List ℕ) :=
  match s with
  | 0 :: s' => if emptyB pr.n M then some s' else none
  | 1 :: s' =>
    match s'.drop pr.n with
    | f :: s2 =>
      if (s'.take pr.n).headD 0 < pr.rounds then
        facetLoop pr F (s'.take pr.n) (pairsOf (s2.take (2 * f))) M (s2.drop (2 * f))
      else none
    | [] => none
  | _ => none

def go (pr : Params) (fuel : ℕ) : List Bd → List ℕ → Option (List ℕ) :=
  Nat.rec (motive := fun _ => List Bd → List ℕ → Option (List ℕ)) (fun _ _ => none)
    (fun _ F => step pr F) fuel

def check (pr : Params) (fuel : ℕ) (cert : List ℕ) : Bool :=
  match go pr fuel (regM pr.n pr.reg) cert with
  | some [] => true
  | _ => false

section Sound
variable (pr : Params) (hok : pr.Ok) (z : ℕ → ℝ) (hpos : ∀ a < pr.n, 0 < z a) (hz0 : z 0 = 1)

include hok hpos hz0

theorem facetLoop_sound (F : List Bd → List ℕ → Option (List ℕ))
    (hF : ∀ M s r, F M s = some r → Valid pr.n z M → Hit pr z) (key : List ℕ)
    (hkey : key.headD 0 < pr.rounds) :
    ∀ (fs : List (ℕ × ℕ)) (M : List Bd) (s r : List ℕ),
      facetLoop pr F key fs M s = some r → Valid pr.n z M → Hit pr z := by
  intro fs
  induction fs with
  | nil =>
    intro M s r h hV
    unfold facetLoop at h
    split at h
    · rename_i hl
      rw [Bool.or_eq_true] at hl
      rcases hl with he | hl
      · exact absurd (emptyB_sound hV hpos he) id
      · exact leaf_sound pr hok z hpos hz0 key hkey M hV hl
    · simp at h
  | cons ij fs ih =>
    intro M s r h hV
    obtain ⟨i, j⟩ := ij
    unfold facetLoop at h
    split at h
    · rename_i hij
      obtain ⟨hi, hj⟩ := hij
      split at h
      · simp at h
      · rename_i s' hFs
        -- dichotomy on the facet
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
        · -- child
          refine hF _ _ _ hFs (addE_valid hj hi hV ?_)
          right
          refine ⟨by simpa using hLp, fun hs => by simp at hs, fun _ => ?_⟩
          simpa using hlt
        · push Not at hlt
          refine ih _ _ _ h (addE_valid hi hj hV ?_)
          right
          refine ⟨hLq, fun _ => ?_, fun hs => absurd (hs.symm.trans (cellB_s pr key i j)) (by decide)⟩
          linarith
    · simp at h

theorem step_sound (F : List Bd → List ℕ → Option (List ℕ))
    (hF : ∀ M s r, F M s = some r → Valid pr.n z M → Hit pr z) :
    ∀ (M : List Bd) (s r : List ℕ), step pr F M s = some r → Valid pr.n z M → Hit pr z := by
  intro M s r h hV
  unfold step at h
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
        exact facetLoop_sound pr hok z hpos hz0 F hF _ hr _ M _ r h hV
      · simp at h
    · simp at h
  · simp at h

theorem go_sound (fuel : ℕ) :
    ∀ (M : List Bd) (s r : List ℕ), go pr fuel M s = some r → Valid pr.n z M → Hit pr z := by
  induction fuel with
  | zero => intro M s r h; simp [go] at h
  | succ k ih =>
    intro M s r h hV
    exact step_sound pr hok z hpos hz0 (go pr k) ih M s r h hV

end Sound

/-- Extension of `z : Fin d → ℝ` by the base speed `1` at index `0`. -/
def extZ (d : ℕ) (z : Fin d → ℝ) : ℕ → ℝ := fun k =>
  if h : k = 0 then 1 else if h' : k - 1 < d then z ⟨k - 1, h'⟩ else 1

theorem check_sound (pr : Params) (hok : pr.Ok) (fuel : ℕ) (cert : List ℕ)
    (hc : check pr fuel cert = true) (z : Fin pr.d → ℝ) (hz : ∀ i, 1 ≤ z i)
    (hreg : ∀ c ∈ pr.reg, c.i < pr.n ∧ c.j < pr.n ∧ 0 < c.q ∧
      extZ pr.d z c.i * c.q ≤ c.p * extZ pr.d z c.j) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ (pr.hn : ℝ) / pr.hd ∧ LonelyAt ((pr.P : ℝ) / pr.D) z t := by
  have hpos : ∀ a < pr.n, 0 < extZ pr.d z a := by
    intro a ha
    unfold extZ
    split_ifs with h1 h2
    · norm_num
    · exact lt_of_lt_of_le one_pos (hz ⟨a - 1, h2⟩)
    · norm_num
  have hz0 : extZ pr.d z 0 = 1 := by simp [extZ]
  unfold check at hc
  split at hc
  · rename_i hsome
    have hV : Valid pr.n (extZ pr.d z) (regM pr.n pr.reg) := regM_valid pr.reg hreg
    obtain ⟨t, h0, h1, h2, h3⟩ := go_sound pr hok (extZ pr.d z) hpos hz0 fuel _ _ _ hsome hV
    refine ⟨t, h0, h1, h2, fun i => ?_⟩
    have := h3 (i.1 + 1) (by omega) (by unfold Params.n; omega)
    have e : extZ pr.d z (i.1 + 1) = z i := by
      unfold extZ
      simp
    rwa [e] at this
  · simp at hc

end Delta5.WorstTime.Zone
