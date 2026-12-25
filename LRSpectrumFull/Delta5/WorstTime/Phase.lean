/-
  WorstTime/Phase: the phase statement PHI(D, NF, J) at level 1/D, its certificate checker and soundness,
  and Lemma P (reduction of "all runners fast" to PHI).

  Boxes are over `(ρ_1..ρ_NF, X_1..X_NF)`, coordinates stored as naturals over the scale `M`.
  Certificate tokens (pre-order, the first child of a bisection is the upper half):
    `0`              skip: some `hi[i+1] < lo[i]` (sorted side condition violated everywhere);
    `1 j vp vq`      leaf with multiplier `j` and the witness `v = vp/vq`;
    `2 c mid`        bisect coordinate `c` at `mid`.
-/
import LRSpectrumFull.Delta5.WorstTime.Hand

open LonelyTime

namespace Delta5.WorstTime.Phase

structure PCfg where
  D : ℕ
  NF : ℕ
  J : ℕ
  M : ℕ

def setN : List ℕ → ℕ → ℕ → List ℕ
  | [], _, _ => []
  | _ :: l, 0, v => v :: l
  | x :: l, i + 1, v => x :: setN l i v

theorem length_setN (l : List ℕ) (i v : ℕ) : (setN l i v).length = l.length := by
  induction l generalizing i with
  | nil => rfl
  | cons x l ih => cases i <;> simp [setN, ih]

theorem getD_setN (l : List ℕ) (i j v : ℕ) :
    (setN l i v).getD j 0 = if j = i ∧ i < l.length then v else l.getD j 0 := by
  induction l generalizing i j with
  | nil => simp [setN]
  | cons x l ih =>
    cases i with
    | zero => cases j <;> simp [setN]
    | succ i =>
      cases j with
      | zero => simp [setN]
      | succ j =>
        show (x :: setN l i v).getD (j + 1) 0 =
          if j + 1 = i + 1 ∧ i + 1 < (x :: l).length then v else (x :: l).getD (j + 1) 0
        rw [List.getD_cons_succ, List.getD_cons_succ, ih]
        simp

def leafOK (c : PCfg) (lo hi : List ℕ) (j vp vq : ℕ) : Bool :=
  decide (1 ≤ j) && decide (j ≤ c.J) && decide (0 < vq) && decide (vq ≤ vp * c.D) &&
  decide (vp * c.D + vq ≤ vq * c.D) &&
  (List.range c.NF).all fun i =>
    let Nlo := j * lo.getD (c.NF + i) 0 * vq + vp * lo.getD i 0
    let Nhi := j * hi.getD (c.NF + i) 0 * vq + vp * hi.getD i 0
    let den := c.D * c.M * vq
    let Q := (c.D * Nlo - c.M * vq) / den
    decide (c.M * vq ≤ c.D * Nlo) && decide (Q * den + c.M * vq ≤ c.D * Nlo) &&
      decide (c.D * Nhi + c.M * vq ≤ den * (Q + 1))

def skipOK (c : PCfg) (lo hi : List ℕ) : Bool :=
  (List.range (c.NF - 1)).any fun i => decide (hi.getD (i + 1) 0 < lo.getD i 0)

def step (c : PCfg) (F : List ℕ → List ℕ → List ℕ → Option (List ℕ)) (lo hi : List ℕ) (s : List ℕ) :
    Option (List ℕ) :=
  match s with
  | 0 :: s' => if skipOK c lo hi then some s' else none
  | 1 :: j :: vp :: vq :: s' => if leafOK c lo hi j vp vq then some s' else none
  | 2 :: k :: mid :: s' =>
    if k < 2 * c.NF then
      match F lo (setN hi k mid) s' with
      | none => none
      | some s1 => F (setN lo k mid) hi s1
    else none
  | _ => none

def go (c : PCfg) (fuel : ℕ) : List ℕ → List ℕ → List ℕ → Option (List ℕ) :=
  Nat.rec (motive := fun _ => List ℕ → List ℕ → List ℕ → Option (List ℕ)) (fun _ _ _ => none)
    (fun _ F => step c F) fuel

def check (c : PCfg) (fuel : ℕ) (lo hi : List ℕ) (cert : List ℕ) : Bool :=
  match go c fuel lo hi cert with
  | some [] => true
  | _ => false

/-! ### Soundness -/

def coord (c : PCfg) (ρ X : ℕ → ℝ) (k : ℕ) : ℝ :=
  if k < c.NF then ρ k * c.M else X (k - c.NF) * c.M

def InBox (c : PCfg) (lo hi : List ℕ) (ρ X : ℕ → ℝ) : Prop :=
  ∀ k < 2 * c.NF, ((lo.getD k 0 : ℕ) : ℝ) ≤ coord c ρ X k ∧ coord c ρ X k ≤ (hi.getD k 0 : ℕ)

def Concl (c : PCfg) (ρ X : ℕ → ℝ) : Prop :=
  ∃ j : ℕ, 1 ≤ j ∧ j ≤ c.J ∧ ∃ v : ℝ, 1 / (c.D : ℝ) ≤ v ∧ v ≤ 1 - 1 / (c.D : ℝ) ∧
    ∀ i < c.NF, Good (1 / (c.D : ℝ)) (j * X i + v * ρ i)

theorem leaf_good {D M j vp vq Nlo Nhi Q : ℕ} (hD : 0 < D) (hM : 0 < M) (hvq : 0 < vq)
    {X ρ : ℝ} {xlo xhi rlo rhi : ℕ}
    (hx1 : (xlo : ℝ) ≤ X * M) (hx2 : X * M ≤ xhi) (hr1 : (rlo : ℝ) ≤ ρ * M) (hr2 : ρ * M ≤ rhi)
    (hNlo : Nlo = j * xlo * vq + vp * rlo) (hNhi : Nhi = j * xhi * vq + vp * rhi)
    (h1 : Q * (D * M * vq) + M * vq ≤ D * Nlo) (h2 : D * Nhi + M * vq ≤ (D * M * vq) * (Q + 1)) :
    Good (1 / (D : ℝ)) (j * X + (vp / vq) * ρ) := by
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hvq' : (0 : ℝ) < vq := by exact_mod_cast hvq
  have hMv : (0 : ℝ) < M * vq := by positivity
  set A : ℝ := j * X + (vp / vq) * ρ with hA
  have hAM : A * (M * vq) = j * vq * (X * M) + vp * (ρ * M) := by
    rw [hA]; field_simp
  have hlo : (Nlo : ℝ) ≤ A * (M * vq) := by
    rw [hAM, hNlo]; push_cast
    have a1 : (j : ℝ) * vq * xlo ≤ j * vq * (X * M) := mul_le_mul_of_nonneg_left hx1 (by positivity)
    have a2 : (vp : ℝ) * rlo ≤ vp * (ρ * M) := mul_le_mul_of_nonneg_left hr1 (by positivity)
    nlinarith
  have hhi : A * (M * vq) ≤ Nhi := by
    rw [hAM, hNhi]; push_cast
    have a1 : (j : ℝ) * vq * (X * M) ≤ j * vq * xhi := mul_le_mul_of_nonneg_left hx2 (by positivity)
    have a2 : (vp : ℝ) * (ρ * M) ≤ vp * rhi := mul_le_mul_of_nonneg_left hr2 (by positivity)
    nlinarith
  have h1' : (Q : ℝ) * (D * M * vq) + M * vq ≤ D * Nlo := by exact_mod_cast h1
  have h2' : (D : ℝ) * Nhi + M * vq ≤ (D * M * vq) * (Q + 1) := by exact_mod_cast h2
  refine good_of_icc (Q : ℤ) ?_ ?_
  · push_cast
    have : ((Q : ℝ) + 1 / D) * (M * vq) ≤ A * (M * vq) := by
      refine le_trans ?_ hlo
      have : ((Q : ℝ) + 1 / D) * (M * vq) = ((Q : ℝ) * (D * M * vq) + M * vq) / D := by field_simp
      rw [this, div_le_iff₀ hD']; linarith
    exact le_of_mul_le_mul_right this hMv
  · push_cast
    have : A * (M * vq) ≤ ((Q : ℝ) + 1 - 1 / D) * (M * vq) := by
      refine le_trans hhi ?_
      have : ((Q : ℝ) + 1 - 1 / D) * (M * vq) = ((D * M * vq) * (Q + 1) - M * vq) / D := by field_simp
      rw [this, le_div_iff₀ hD']; linarith
    exact le_of_mul_le_mul_right this hMv

theorem leafOK_sound (c : PCfg) (hD : 0 < c.D) (hM : 0 < c.M) {lo hi : List ℕ} {j vp vq : ℕ}
    (h : leafOK c lo hi j vp vq = true) {ρ X : ℕ → ℝ} (hb : InBox c lo hi ρ X) : Concl c ρ X := by
  unfold leafOK at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨⟨⟨hj1, hj2⟩, hvq⟩, hv1⟩, hv2⟩, hall⟩ := h
  refine ⟨j, hj1, hj2, (vp : ℝ) / vq, ?_, ?_, fun i hi' => ?_⟩
  · have hvq' : (0 : ℝ) < vq := by exact_mod_cast hvq
    rw [div_le_div_iff₀ (by exact_mod_cast hD) hvq']
    have : (vq : ℝ) ≤ vp * c.D := by exact_mod_cast hv1
    linarith
  · have hvq' : (0 : ℝ) < vq := by exact_mod_cast hvq
    have hD' : (0 : ℝ) < c.D := by exact_mod_cast hD
    rw [le_sub_iff_add_le, div_add_div _ _ hvq'.ne' hD'.ne', div_le_one (by positivity)]
    have : (vp : ℝ) * c.D + vq ≤ vq * c.D := by exact_mod_cast hv2
    linarith
  · have hρ := hb i (by omega)
    have hX := hb (c.NF + i) (by omega)
    simp only [coord, if_pos hi', show ¬ (c.NF + i < c.NF) by omega, if_false,
      Nat.add_sub_cancel_left] at hρ hX
    have := hall i hi'
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    obtain ⟨⟨a1, a2⟩, a3⟩ := this
    exact leaf_good hD hM hvq hX.1 hX.2 hρ.1 hρ.2 rfl rfl a2 a3

theorem InBox.bisect {c : PCfg} {lo hi : List ℕ} {ρ X : ℕ → ℝ} (hb : InBox c lo hi ρ X)
    (hlo : lo.length = 2 * c.NF) (hhi : hi.length = 2 * c.NF) {k : ℕ} (hk : k < 2 * c.NF) (mid : ℕ) :
    InBox c lo (setN hi k mid) ρ X ∨ InBox c (setN lo k mid) hi ρ X := by
  rcases le_total (coord c ρ X k) (mid : ℝ) with h | h
  · left
    intro k' hk'
    obtain ⟨b1, b2⟩ := hb k' hk'
    refine ⟨b1, ?_⟩
    rw [getD_setN]
    split_ifs with hc
    · rw [hc.1]; exact h
    · exact b2
  · right
    intro k' hk'
    obtain ⟨b1, b2⟩ := hb k' hk'
    refine ⟨?_, b2⟩
    rw [getD_setN]
    split_ifs with hc
    · rw [hc.1]; exact h
    · exact b1

section Sound
variable (c : PCfg) (hD : 0 < c.D) (hM : 0 < c.M)
include hD hM

theorem step_sound (F : List ℕ → List ℕ → List ℕ → Option (List ℕ))
    (hF : ∀ lo hi s r, lo.length = 2 * c.NF → hi.length = 2 * c.NF → F lo hi s = some r →
      ∀ ρ X : ℕ → ℝ, (∀ i, i + 1 < c.NF → ρ i ≤ ρ (i + 1)) → InBox c lo hi ρ X → Concl c ρ X)
    (lo hi s r : List ℕ) (hlo : lo.length = 2 * c.NF) (hhi : hi.length = 2 * c.NF)
    (h : step c F lo hi s = some r) (ρ X : ℕ → ℝ) (hs : ∀ i, i + 1 < c.NF → ρ i ≤ ρ (i + 1))
    (hb : InBox c lo hi ρ X) : Concl c ρ X := by
  unfold step at h
  split at h
  · rename_i s'
    split at h
    · rename_i hk
      exfalso
      unfold skipOK at hk
      rw [List.any_eq_true] at hk
      obtain ⟨i, hi_, hlt⟩ := hk
      rw [List.mem_range] at hi_
      simp only [decide_eq_true_eq] at hlt
      have h1 := hb (i + 1) (by omega)
      have h2 := hb i (by omega)
      simp only [coord, show i + 1 < c.NF by omega, if_true, show i < c.NF by omega] at h1 h2
      have h3 := hs i (by omega)
      have h4 : ((hi.getD (i + 1) 0 : ℕ) : ℝ) < (lo.getD i 0 : ℕ) := by exact_mod_cast hlt
      have hM' : (0 : ℝ) < c.M := by exact_mod_cast hM
      have := mul_le_mul_of_nonneg_right h3 hM'.le
      linarith [h1.2, h2.1]
    · simp at h
  · rename_i j vp vq s'
    split at h
    · rename_i hl; exact leafOK_sound c hD hM hl hb
    · simp at h
  · rename_i k mid s'
    split at h
    · rename_i hk
      split at h
      · simp at h
      · rename_i s1 hs1
        rcases InBox.bisect hb hlo hhi hk mid with hb' | hb'
        · exact hF lo (setN hi k mid) s' s1 hlo (by rw [length_setN]; exact hhi) hs1 ρ X hs hb'
        · exact hF (setN lo k mid) hi s1 r (by rw [length_setN]; exact hlo) hhi h ρ X hs hb'
    · simp at h
  · simp at h

theorem go_sound (fuel : ℕ) :
    ∀ lo hi s r, lo.length = 2 * c.NF → hi.length = 2 * c.NF → go c fuel lo hi s = some r →
      ∀ ρ X : ℕ → ℝ, (∀ i, i + 1 < c.NF → ρ i ≤ ρ (i + 1)) → InBox c lo hi ρ X → Concl c ρ X := by
  induction fuel with
  | zero => intro lo hi s r _ _ h; simp [go] at h
  | succ k ih =>
    intro lo hi s r hlo hhi h ρ X hs hb
    exact step_sound c hD hM (go c k) ih lo hi s r hlo hhi h ρ X hs hb

end Sound

end Delta5.WorstTime.Phase
