/-
  WorstTime/RunH: the zone certificate interpreter with delegated holes.

  Same stream as `Run.go`, plus the token `2` (a hole): the current zone matrix `M` is accepted when some
  matrix `M'` of the public hole list `HL` is weaker than `M` (`weakerM`); the chunk theorems then prove
  `ChunkOK` for every `M' ∈ HL` (a certificate subtree started at the matrix `M'`).  `HolesOK`/`TopHolesOK`
  are the statements exported by the assembly modules; `check_sound_H` is the soundness theorem.
-/
import LRSpectrumFull.Delta5.WorstTime.Run

open LonelyTime

namespace Delta5.WorstTime.Zone

/-- `b` is a weaker bound than `a` (implied by `a`); `b` must be well formed. -/
def weakerB (b a : Bd) : Bool :=
  (b.p == 0) || (decide (0 < b.q) && (a.p != 0) &&
    (decide (a.p * b.q < b.p * a.q) || (decide (a.p * b.q = b.p * a.q) && (a.s || !b.s))))

theorem weakerB_sat {x y : ℝ} {a b : Bd} (hy : 0 < y) (ha : a.sat x y) (hw : weakerB b a = true) :
    b.sat x y := by
  unfold weakerB at hw
  rw [Bool.or_eq_true] at hw
  rcases hw with hb0 | hw
  · left; simpa using hb0
  · simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, Bool.or_eq_true,
      Bool.not_eq_true'] at hw
    obtain ⟨⟨hbq, hap⟩, hcase⟩ := hw
    by_cases hbp : b.p = 0
    · left; exact hbp
    right
    obtain ⟨haq, hw1⟩ := Bd.sat_weak ha hap
    have hbq' : (0 : ℝ) < b.q := by exact_mod_cast hbq
    have haq' : (0 : ℝ) < a.q := by exact_mod_cast haq
    have hbp' : (0 : ℝ) ≤ b.p := by positivity
    have hap' : (0 : ℝ) < a.p := by exact_mod_cast Nat.pos_of_ne_zero hap
    refine ⟨hbq, fun hs => ?_, fun hs => ?_⟩
    · -- weak form
      rcases hcase with hlt | ⟨heq, _⟩
      · have hlt' : (a.p : ℝ) * b.q < b.p * a.q := by exact_mod_cast hlt
        have h1 : x * a.q * b.q ≤ a.p * y * b.q := mul_le_mul_of_nonneg_right hw1 hbq'.le
        have h2 : (a.p : ℝ) * b.q * y < b.p * a.q * y := mul_lt_mul_of_pos_right hlt' hy
        have h3 : (x * b.q) * a.q < (b.p * y) * a.q := by nlinarith
        exact (le_of_lt (lt_of_mul_lt_mul_right h3 haq'.le))
      · have heq' : (a.p : ℝ) * b.q = b.p * a.q := by exact_mod_cast heq
        have h1 : x * a.q * b.q ≤ a.p * y * b.q := mul_le_mul_of_nonneg_right hw1 hbq'.le
        have h3 : (x * b.q) * a.q ≤ (b.p * y) * a.q := by nlinarith
        exact le_of_mul_le_mul_right h3 haq'
    · -- strict form: b.s = true
      rcases hcase with hlt | ⟨heq, hs2⟩
      · have hlt' : (a.p : ℝ) * b.q < b.p * a.q := by exact_mod_cast hlt
        have h1 : x * a.q * b.q ≤ a.p * y * b.q := mul_le_mul_of_nonneg_right hw1 hbq'.le
        have h2 : (a.p : ℝ) * b.q * y < b.p * a.q * y := mul_lt_mul_of_pos_right hlt' hy
        have h3 : (x * b.q) * a.q < (b.p * y) * a.q := by nlinarith
        exact lt_of_mul_lt_mul_right h3 haq'.le
      · have heq' : (a.p : ℝ) * b.q = b.p * a.q := by exact_mod_cast heq
        have has : a.s = true := by
          rcases hs2 with h | h
          · exact h
          · exact absurd hs (by simpa using h)
        have hstrict : x * a.q < a.p * y := by
          rcases ha with h | ⟨_, _, h2⟩
          · exact absurd h hap
          · exact h2 has
        have h1 : x * a.q * b.q < a.p * y * b.q := mul_lt_mul_of_pos_right hstrict hbq'
        have h3 : (x * b.q) * a.q < (b.p * y) * a.q := by nlinarith
        exact lt_of_mul_lt_mul_right h3 haq'.le

def weakerM (n : ℕ) (M' M : List Bd) : Bool :=
  (List.range n).all fun a => (List.range n).all fun b => weakerB (getB n M' a b) (getB n M a b)

theorem weakerM_valid {n : ℕ} {z : ℕ → ℝ} {M' M : List Bd} (hpos : ∀ a < n, 0 < z a)
    (hV : Valid n z M) (hw : weakerM n M' M = true) : Valid n z M' := by
  intro a b ha hb
  unfold weakerM at hw
  rw [List.all_eq_true] at hw
  have := hw a (List.mem_range.2 ha)
  rw [List.all_eq_true] at this
  exact weakerB_sat (hpos b hb) (hV a b ha hb) (this b (List.mem_range.2 hb))

def holeOK (n : ℕ) (HL : List (List Bd)) (M : List Bd) : Bool := HL.any fun M' => weakerM n M' M

/-- Facets of the current node, in order; `F` is the interpreter at the lower fuel. -/
def facetLoopH (pr : Params) (HL : List (List Bd)) (F : List Bd → List ℕ → Option (List ℕ)) (key : List ℕ) :
    List (ℕ × ℕ) → List Bd → List ℕ → Option (List ℕ)
  | [], M, s => if (emptyB pr.n M || leafOK pr key M) = true then some s else none
  | (i, j) :: fs, M, s =>
    if i < pr.n ∧ j < pr.n then
      match F (addE pr.n M j i ⟨(cellB pr key i j).q, (cellB pr key i j).p, true⟩) s with
      | none => none
      | some s' => facetLoopH pr HL F key fs (addE pr.n M i j (cellB pr key i j)) s'
    else none

def stepH (pr : Params) (HL : List (List Bd)) (F : List Bd → List ℕ → Option (List ℕ)) (M : List Bd)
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
  | 2 :: s' => if holeOK pr.n HL M then some s' else none
  | _ => none

def goH (pr : Params) (HL : List (List Bd)) (fuel : ℕ) : List Bd → List ℕ → Option (List ℕ) :=
  Nat.rec (motive := fun _ => List Bd → List ℕ → Option (List ℕ)) (fun _ _ => none)
    (fun _ F => stepH pr HL F) fuel

/-- A chunk: the certificate `cert` covers every `z` valid for the matrix `M'`. -/
def chunkCheck (pr : Params) (fuel : ℕ) (M' : List Bd) (cert : List ℕ) : Bool :=
  match goH pr [] fuel M' cert with
  | some [] => true
  | _ => false

def topCheck (pr : Params) (fuel : ℕ) (HL : List (List Bd)) (cert : List ℕ) : Bool :=
  match goH pr HL fuel (regM pr.n pr.reg) cert with
  | some [] => true
  | _ => false

def ChunkOK (pr : Params) (fuel : ℕ) (M' : List Bd) : Prop := ∃ s : List ℕ, chunkCheck pr fuel M' s = true

def HolesOK (pr : Params) (fuel : ℕ) : List (List Bd) → Prop :=
  List.rec (motive := fun _ => Prop) True (fun M' _ ih => ChunkOK pr fuel M' ∧ ih)

def TopHolesOK (pr : Params) (fuel : ℕ) : Prop :=
  ∃ (s : List ℕ) (HL : List (List Bd)), topCheck pr fuel HL s = true ∧ HolesOK pr fuel HL

section SoundH
variable (pr : Params) (hok : pr.Ok) (z : ℕ → ℝ) (hpos : ∀ a < pr.n, 0 < z a) (hz0 : z 0 = 1)
  (HL : List (List Bd)) (hHL : ∀ M' ∈ HL, Valid pr.n z M' → Hit pr z)

include hok hpos hz0 hHL

theorem facetLoopH_sound (F : List Bd → List ℕ → Option (List ℕ))
    (hF : ∀ M s r, F M s = some r → Valid pr.n z M → Hit pr z) (key : List ℕ)
    (hkey : key.headD 0 < pr.rounds) :
    ∀ (fs : List (ℕ × ℕ)) (M : List Bd) (s r : List ℕ),
      facetLoopH pr HL F key fs M s = some r → Valid pr.n z M → Hit pr z := by
  intro fs
  induction fs with
  | nil =>
    intro M s r h hV
    unfold facetLoopH at h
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
    unfold facetLoopH at h
    split at h
    · rename_i hij
      obtain ⟨hi, hj⟩ := hij
      split at h
      · simp at h
      · rename_i s' hFs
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
        · refine hF _ _ _ hFs (addE_valid hj hi hV ?_)
          right
          refine ⟨by simpa using hLp, fun hs => by simp at hs, fun _ => ?_⟩
          simpa using hlt
        · push Not at hlt
          refine ih _ _ _ h (addE_valid hi hj hV ?_)
          right
          refine ⟨hLq, fun _ => ?_, fun hs => absurd (hs.symm.trans (cellB_s pr key i j)) (by decide)⟩
          linarith
    · simp at h

theorem stepH_sound (F : List Bd → List ℕ → Option (List ℕ))
    (hF : ∀ M s r, F M s = some r → Valid pr.n z M → Hit pr z) :
    ∀ (M : List Bd) (s r : List ℕ), stepH pr HL F M s = some r → Valid pr.n z M → Hit pr z := by
  intro M s r h hV
  unfold stepH at h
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
  · rename_i s'
    split at h
    · rename_i hh
      unfold holeOK at hh
      rw [List.any_eq_true] at hh
      obtain ⟨M', hM', hw⟩ := hh
      exact hHL M' hM' (weakerM_valid hpos hV hw)
    · simp at h
  · simp at h

theorem goH_sound (fuel : ℕ) :
    ∀ (M : List Bd) (s r : List ℕ), goH pr HL fuel M s = some r → Valid pr.n z M → Hit pr z := by
  induction fuel with
  | zero => intro M s r h; simp [goH] at h
  | succ k ih =>
    intro M s r h hV
    exact stepH_sound pr hok z hpos hz0 HL hHL (goH pr HL k) ih M s r h hV

end SoundH

/-- A chunk covers every `z` valid for its matrix. -/
theorem chunk_sound (pr : Params) (hok : pr.Ok) (fuel : ℕ) (M' : List Bd) (hc : ChunkOK pr fuel M')
    (z : ℕ → ℝ) (hpos : ∀ a < pr.n, 0 < z a) (hz0 : z 0 = 1) (hV : Valid pr.n z M') : Hit pr z := by
  obtain ⟨s, hs⟩ := hc
  unfold chunkCheck at hs
  split at hs
  · rename_i hsome
    exact goH_sound pr hok z hpos hz0 [] (by simp) fuel M' s _ hsome hV
  · simp at hs

theorem holesOK_mem (pr : Params) (fuel : ℕ) : ∀ (HL : List (List Bd)), HolesOK pr fuel HL →
    ∀ M' ∈ HL, ChunkOK pr fuel M' := by
  intro HL
  induction HL with
  | nil => intro _ M' hM; simp at hM
  | cons M0 HL ih =>
    intro h M' hM
    rcases List.mem_cons.1 hM with rfl | hM
    · exact h.1
    · exact ih h.2 M' hM

theorem check_sound_H (pr : Params) (hok : pr.Ok) (fuel : ℕ) (hT : TopHolesOK pr fuel)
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
  unfold topCheck at hc
  split at hc
  · rename_i hsome
    have hV : Valid pr.n (extZ pr.d z) (regM pr.n pr.reg) := regM_valid pr.reg hreg
    obtain ⟨t, h0, h1, h2, h3⟩ := goH_sound pr hok (extZ pr.d z) hpos hz0 HL hHL fuel _ _ _ hsome hV
    refine ⟨t, h0, h1, h2, fun i => ?_⟩
    have := h3 (i.1 + 1) (by omega) (by unfold Params.n; omega)
    have e : extZ pr.d z (i.1 + 1) = z i := by
      unfold extZ
      simp
    rwa [e] at this
  · simp at hc

end Delta5.WorstTime.Zone
