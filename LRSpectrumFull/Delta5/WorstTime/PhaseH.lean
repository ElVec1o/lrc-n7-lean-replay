/-
  WorstTime/PhaseH: the phase certificate checker with three side conditions (sorted, cap, harmonic) and
  delegated holes, for PHI(6, 3, 4).

  Tokens: `0` skip (a side condition fails on the whole box), `1 j vp vq` leaf, `2 k mid` bisection (lower half
  first), `3` hole: the box `(lo, hi)` must be a member of the public hole list `HL`; the chunk theorems then
  prove `ChunkOKP` for every member.  Side conditions (domain `Dom`): `ρ_0 ≤ ρ_1 ≤ ρ_2`, `ρ_2 ≤ cap ρ_1` and
  `w_1/ρ_0 + w_2/ρ_1 + w_3/ρ_2 > W`.
-/
import LRSpectrumFull.Delta5.WorstTime.Phase

open LonelyTime

namespace Delta5.WorstTime.Phase

structure PCfgH where
  c : PCfg
  cap : ℕ
  w1 : ℕ
  w2 : ℕ
  w3 : ℕ
  W : ℕ

def Dom (h : PCfgH) (ρ : ℕ → ℝ) : Prop :=
  (∀ i, i + 1 < h.c.NF → ρ i ≤ ρ (i + 1)) ∧ ρ 2 ≤ h.cap * ρ 1 ∧
    (h.W : ℝ) < h.w1 / ρ 0 + h.w2 / ρ 1 + h.w3 / ρ 2

def skipOKH (h : PCfgH) (lo hi : List ℕ) : Bool :=
  skipOK h.c lo hi || decide (h.cap * hi.getD 1 0 < lo.getD 2 0) ||
    (decide (0 < lo.getD 0 0) && decide (0 < lo.getD 1 0) && decide (0 < lo.getD 2 0) &&
      decide (h.w1 * h.c.M * (lo.getD 1 0 * lo.getD 2 0) + h.w2 * h.c.M * (lo.getD 0 0 * lo.getD 2 0) +
        h.w3 * h.c.M * (lo.getD 0 0 * lo.getD 1 0) ≤ h.W * (lo.getD 0 0 * lo.getD 1 0 * lo.getD 2 0)))

def holeOKP (HL : List (List ℕ × List ℕ)) (lo hi : List ℕ) : Bool :=
  HL.any fun p => decide (p.1 = lo) && decide (p.2 = hi)

def stepP (h : PCfgH) (HL : List (List ℕ × List ℕ)) (F : List ℕ → List ℕ → List ℕ → Option (List ℕ))
    (lo hi : List ℕ) (s : List ℕ) : Option (List ℕ) :=
  match s with
  | 0 :: s' => if skipOKH h lo hi then some s' else none
  | 1 :: j :: vp :: vq :: s' => if leafOK h.c lo hi j vp vq then some s' else none
  | 2 :: k :: mid :: s' =>
    if k < 2 * h.c.NF then
      match F lo (setN hi k mid) s' with
      | none => none
      | some s1 => F (setN lo k mid) hi s1
    else none
  | 3 :: s' => if holeOKP HL lo hi then some s' else none
  | _ => none

def goP (h : PCfgH) (HL : List (List ℕ × List ℕ)) (fuel : ℕ) : List ℕ → List ℕ → List ℕ → Option (List ℕ) :=
  Nat.rec (motive := fun _ => List ℕ → List ℕ → List ℕ → Option (List ℕ)) (fun _ _ _ => none)
    (fun _ F => stepP h HL F) fuel

def chunkCheckP (h : PCfgH) (fuel : ℕ) (lo hi : List ℕ) (cert : List ℕ) : Bool :=
  match goP h [] fuel lo hi cert with
  | some [] => true
  | _ => false

def topCheckP (h : PCfgH) (fuel : ℕ) (lo hi : List ℕ) (HL : List (List ℕ × List ℕ)) (cert : List ℕ) : Bool :=
  match goP h HL fuel lo hi cert with
  | some [] => true
  | _ => false

def ChunkOKP (h : PCfgH) (fuel : ℕ) (lo hi : List ℕ) : Prop :=
  ∃ s : List ℕ, chunkCheckP h fuel lo hi s = true

def HolesOKP (h : PCfgH) (fuel : ℕ) : List (List ℕ × List ℕ) → Prop :=
  List.rec (motive := fun _ => Prop) True (fun p _ ih => ChunkOKP h fuel p.1 p.2 ∧ ih)

def TopHolesOKP (h : PCfgH) (fuel : ℕ) (lo hi : List ℕ) : Prop :=
  ∃ (s : List ℕ) (HL : List (List ℕ × List ℕ)), topCheckP h fuel lo hi HL s = true ∧ HolesOKP h fuel HL

theorem skipOKH_false (h : PCfgH) (hNF : h.c.NF = 3) (hM : 0 < h.c.M) {lo hi : List ℕ} {ρ X : ℕ → ℝ}
    (hd : Dom h ρ) (hb : InBox h.c lo hi ρ X) : skipOKH h lo hi = false := by
  by_contra hk
  have hk' : skipOKH h lo hi = true := by simpa using hk
  have hM' : (0 : ℝ) < h.c.M := by exact_mod_cast hM
  obtain ⟨hs, hcap, hharm⟩ := hd
  unfold skipOKH at hk'
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hk'
  have b0 := hb 0 (by omega)
  have b1 := hb 1 (by omega)
  have b2 := hb 2 (by omega)
  simp only [coord, hNF, show (0 : ℕ) < 3 by omega, show (1 : ℕ) < 3 by omega, show (2 : ℕ) < 3 by omega,
    if_true] at b0 b1 b2
  rcases hk' with (hk1 | hk2) | ⟨⟨⟨hl0, hl1⟩, hl2⟩, hineq⟩
  · -- sorted skip
    unfold skipOK at hk1
    rw [List.any_eq_true] at hk1
    obtain ⟨i, hi_, hlt⟩ := hk1
    rw [List.mem_range] at hi_
    simp only [decide_eq_true_eq] at hlt
    have hi2 : i < 2 := by rw [hNF] at hi_; omega
    have h4 : ((hi.getD (i + 1) 0 : ℕ) : ℝ) < (lo.getD i 0 : ℕ) := by exact_mod_cast hlt
    have h3 := hs i (by omega)
    interval_cases i
    · have := mul_le_mul_of_nonneg_right h3 hM'.le
      linarith [b1.2, b0.1]
    · have := mul_le_mul_of_nonneg_right h3 hM'.le
      linarith [b2.2, b1.1]
  · -- cap skip
    have h4 : ((h.cap * hi.getD 1 0 : ℕ) : ℝ) < (lo.getD 2 0 : ℕ) := by exact_mod_cast hk2
    push_cast at h4
    have h5 : (h.cap : ℝ) * (ρ 1 * h.c.M) ≤ h.cap * (hi.getD 1 0 : ℕ) :=
      mul_le_mul_of_nonneg_left b1.2 (by positivity)
    have h6 := mul_le_mul_of_nonneg_right hcap hM'.le
    nlinarith [b2.1]
  · -- harmonic skip
    have l0 : (0 : ℝ) < (lo.getD 0 0 : ℕ) := by exact_mod_cast hl0
    have l1 : (0 : ℝ) < (lo.getD 1 0 : ℕ) := by exact_mod_cast hl1
    have l2 : (0 : ℝ) < (lo.getD 2 0 : ℕ) := by exact_mod_cast hl2
    have hineq' : (h.w1 : ℝ) * h.c.M * ((lo.getD 1 0 : ℕ) * (lo.getD 2 0 : ℕ)) +
        h.w2 * h.c.M * ((lo.getD 0 0 : ℕ) * (lo.getD 2 0 : ℕ)) +
        h.w3 * h.c.M * ((lo.getD 0 0 : ℕ) * (lo.getD 1 0 : ℕ)) ≤
        h.W * ((lo.getD 0 0 : ℕ) * (lo.getD 1 0 : ℕ) * (lo.getD 2 0 : ℕ)) := by exact_mod_cast hineq
    have r0 : 0 < ρ 0 := by
      by_contra hneg; push Not at hneg
      nlinarith [b0.1]
    have r1 : 0 < ρ 1 := by
      by_contra hneg; push Not at hneg
      nlinarith [b1.1]
    have r2 : 0 < ρ 2 := by
      by_contra hneg; push Not at hneg
      nlinarith [b2.1]
    -- each term: w_i/ρ_i ≤ w_i M / l_i
    have t : ∀ (w : ℕ) (r : ℝ) (l : ℝ), 0 < r → 0 < l → l ≤ r * h.c.M → (w : ℝ) / r ≤ w * h.c.M / l := by
      intro w r l hr hl hlr
      rw [div_le_div_iff₀ hr hl]
      have : (w : ℝ) * l ≤ w * (r * h.c.M) := mul_le_mul_of_nonneg_left hlr (by positivity)
      nlinarith
    have s0 := t h.w1 (ρ 0) _ r0 l0 b0.1
    have s1 := t h.w2 (ρ 1) _ r1 l1 b1.1
    have s2 := t h.w3 (ρ 2) _ r2 l2 b2.1
    have hsum : (h.w1 : ℝ) * h.c.M / (lo.getD 0 0 : ℕ) + h.w2 * h.c.M / (lo.getD 1 0 : ℕ) +
        h.w3 * h.c.M / (lo.getD 2 0 : ℕ) ≤ h.W := by
      rw [div_add_div _ _ l0.ne' l1.ne', div_add_div _ _ (mul_pos l0 l1).ne' l2.ne', div_le_iff₀ (by positivity)]
      nlinarith
    linarith

section SoundP
variable (h : PCfgH) (hD : 0 < h.c.D) (hM : 0 < h.c.M) (hNF : h.c.NF = 3)
  (HL : List (List ℕ × List ℕ))
  (hHL : ∀ p ∈ HL, p.1.length = 2 * h.c.NF → p.2.length = 2 * h.c.NF →
    ∀ ρ X : ℕ → ℝ, Dom h ρ → InBox h.c p.1 p.2 ρ X → Concl h.c ρ X)
include hD hM hNF hHL

theorem stepP_sound (F : List ℕ → List ℕ → List ℕ → Option (List ℕ))
    (hF : ∀ lo hi s r, lo.length = 2 * h.c.NF → hi.length = 2 * h.c.NF → F lo hi s = some r →
      ∀ ρ X : ℕ → ℝ, Dom h ρ → InBox h.c lo hi ρ X → Concl h.c ρ X)
    (lo hi s r : List ℕ) (hlo : lo.length = 2 * h.c.NF) (hhi : hi.length = 2 * h.c.NF)
    (hs : stepP h HL F lo hi s = some r) (ρ X : ℕ → ℝ) (hd : Dom h ρ)
    (hb : InBox h.c lo hi ρ X) : Concl h.c ρ X := by
  unfold stepP at hs
  split at hs
  · rename_i s'
    split at hs
    · rename_i hk
      rw [skipOKH_false h hNF hM hd hb] at hk
      exact absurd hk (by simp)
    · simp at hs
  · rename_i j vp vq s'
    split at hs
    · rename_i hl; exact leafOK_sound h.c hD hM hl hb
    · simp at hs
  · rename_i k mid s'
    split at hs
    · rename_i hk
      split at hs
      · simp at hs
      · rename_i s1 hs1
        rcases InBox.bisect hb hlo hhi hk mid with hb' | hb'
        · exact hF lo (setN hi k mid) s' s1 hlo (by rw [length_setN]; exact hhi) hs1 ρ X hd hb'
        · exact hF (setN lo k mid) hi s1 r (by rw [length_setN]; exact hlo) hhi hs ρ X hd hb'
    · simp at hs
  · rename_i s'
    split at hs
    · rename_i hh
      unfold holeOKP at hh
      rw [List.any_eq_true] at hh
      obtain ⟨p, hp, hpe⟩ := hh
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hpe
      obtain ⟨e1, e2⟩ := hpe
      have := hHL p hp (by rw [e1]; exact hlo) (by rw [e2]; exact hhi) ρ X hd
      rw [e1, e2] at this
      exact this hb
    · simp at hs
  · simp at hs

theorem goP_sound (fuel : ℕ) :
    ∀ lo hi s r, lo.length = 2 * h.c.NF → hi.length = 2 * h.c.NF → goP h HL fuel lo hi s = some r →
      ∀ ρ X : ℕ → ℝ, Dom h ρ → InBox h.c lo hi ρ X → Concl h.c ρ X := by
  induction fuel with
  | zero => intro lo hi s r _ _ hh; simp [goP] at hh
  | succ k ih =>
    intro lo hi s r hlo hhi hh ρ X hd hb
    exact stepP_sound h hD hM hNF HL hHL (goP h HL k) ih lo hi s r hlo hhi hh ρ X hd hb

end SoundP

theorem chunkP_sound (h : PCfgH) (hD : 0 < h.c.D) (hM : 0 < h.c.M) (hNF : h.c.NF = 3) (fuel : ℕ)
    (lo hi : List ℕ) (hc : ChunkOKP h fuel lo hi) (hlo : lo.length = 2 * h.c.NF) (hhi : hi.length = 2 * h.c.NF) :
    ∀ ρ X : ℕ → ℝ, Dom h ρ → InBox h.c lo hi ρ X → Concl h.c ρ X := by
  obtain ⟨s, hs⟩ := hc
  unfold chunkCheckP at hs
  split at hs
  · rename_i hsome
    exact goP_sound h hD hM hNF [] (by simp) fuel lo hi s _ hlo hhi hsome
  · simp at hs

theorem holesOKP_mem (h : PCfgH) (fuel : ℕ) : ∀ (HL : List (List ℕ × List ℕ)), HolesOKP h fuel HL →
    ∀ p ∈ HL, ChunkOKP h fuel p.1 p.2 := by
  intro HL
  induction HL with
  | nil => intro _ p hp; simp at hp
  | cons p0 HL ih =>
    intro hh p hp
    rcases List.mem_cons.1 hp with rfl | hp
    · exact hh.1
    · exact ih hh.2 p hp

/-- Soundness of the assembled certificate. -/
theorem topP_sound (h : PCfgH) (hD : 0 < h.c.D) (hM : 0 < h.c.M) (hNF : h.c.NF = 3) (fuel : ℕ)
    (lo hi : List ℕ) (hlo : lo.length = 2 * h.c.NF) (hhi : hi.length = 2 * h.c.NF)
    (hT : TopHolesOKP h fuel lo hi) :
    ∀ ρ X : ℕ → ℝ, Dom h ρ → InBox h.c lo hi ρ X → Concl h.c ρ X := by
  obtain ⟨s, HL, hc, hh⟩ := hT
  have hHL : ∀ p ∈ HL, p.1.length = 2 * h.c.NF → p.2.length = 2 * h.c.NF →
      ∀ ρ X : ℕ → ℝ, Dom h ρ → InBox h.c p.1 p.2 ρ X → Concl h.c ρ X := by
    intro p hp h1 h2
    exact chunkP_sound h hD hM hNF fuel p.1 p.2 (holesOKP_mem h fuel HL hh p hp) h1 h2
  unfold topCheckP at hc
  split at hc
  · rename_i hsome
    exact goP_sound h hD hM hNF HL hHL fuel lo hi s _ hlo hhi hsome
  · simp at hc

end Delta5.WorstTime.Phase
