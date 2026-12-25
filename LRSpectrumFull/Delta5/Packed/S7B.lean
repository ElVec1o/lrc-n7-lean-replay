import Mathlib
import LRSpectrumFull.Delta5.Packed.S7A
import LRSpectrumFull.Delta5.Packed.Core2

/-!
# Packed.S7B: soundness of the packed walker
-/

namespace Delta5.Packed
open Delta5.N7K4 (Valid Hit mkE okE TT)

/-- semantic content of a pair `(M, X)` -/
def SemP (D : ℕ) (M X : ℕ) : Prop :=
  ∀ z : ℕ → ℝ, z 0 = 1 → (∀ k, k ≤ 7 → 0 < z k) → ValidL M z → Valid X z → Hit D z

def RecOK (D : ℕ) (rec : ℕ → ℕ → ℕ → List (ℕ × ℕ) → Res) : Prop :=
  ∀ M X c H res, InvM M → rec M X c H = some res →
    res.2.Sublist H ∧ ((∀ h ∈ H, SemP D h.1 h.2) → SemP D M X)

theorem mkE_lt_TT (p q : ℕ) : mkE p q < TT := Delta5.N7K4.mkE_lt p q

theorem valid_cond_xset {X : ℕ} {z : ℕ → ℝ} (hV : Valid X z) (b : Bool) (i j p q : ℕ) (hi : i < 8) (hj : j < 8)
    (h : z i * (q : ℝ) ≤ (p : ℝ) * z j) :
    Valid (cond b (xset X (Nat.add (Nat.mul 8 i) j) (mkx p q)) X) z := by
  cases b
  · exact hV
  · simp only [cond_true]
    apply valid_xset hV _ _ (by rw [mkx_eq]; exact mkE_lt_TT p q)
    intro hk
    have e1 : (Nat.add (Nat.mul 8 i) j) / 8 = i := by show (8 * i + j) / 8 = i; omega
    have e2 : (Nat.add (Nat.mul 8 i) j) % 8 = j := by show (8 * i + j) % 8 = j; omega
    rw [e1, e2, mkx_eq]
    exact Delta5.N7K4.mkE_ok z i j p q h

theorem splitStep_sound (D : ℕ) (rec : ℕ → ℕ → ℕ → List (ℕ × ℕ) → Res) (hrec : RecOK D rec)
    (M X t r : ℕ) (H : List (ℕ × ℕ)) (res : ℕ × List (ℕ × ℕ)) (hM : InvM M)
    (h : splitStep rec M X t r H = some res) :
    res.2.Sublist H ∧ ((∀ h ∈ H, SemP D h.1 h.2) → SemP D M X) := by
  unfold splitStep at h
  generalize fld t 16 32 = p at h
  generalize fld t 48 32 = q at h
  generalize fld t 4 4 = i at h
  generalize fld t 8 4 = j at h
  generalize fld t 12 1 = w1 at h
  generalize fld t 13 1 = w2 at h
  cases hg : (Nat.blt 0 p && Nat.blt 0 q && Nat.blt i 8 && Nat.blt j 8 &&
        Nat.blt (cfix p q) CMAX && Nat.blt (cfix q p) CMAX)
  · rw [hg] at h; simp at h
  · rw [hg] at h
    simp only [cond_true] at h
    simp only [Bool.and_eq_true, Nat.blt_eq] at hg
    obtain ⟨⟨⟨⟨⟨hp, hq⟩, hi⟩, hj⟩, hc1⟩, hc2⟩ := hg
    cases h1 : rec (updF M i j (cfix p q))
        (cond (Nat.beq w1 1) (xset X (Nat.add (Nat.mul 8 i) j) (mkx p q)) X) r H with
    | none => rw [h1] at h; simp at h
    | some res1 =>
      rw [h1] at h
      simp only at h
      obtain ⟨hs1, hsem1⟩ := hrec _ _ _ _ _ (updF_inv hM i j _ hc1) h1
      obtain ⟨hs2, hsem2⟩ := hrec _ _ _ _ _ (updF_inv hM j i _ hc2) h
      refine ⟨hs2.trans hs1, fun hH => ?_⟩
      intro z hz0 hpos hVL hVX
      have c1 := hsem1 hH
      have c2 := hsem2 (fun x hx => hH x (hs1.subset hx))
      have hzi := hpos i (by omega)
      have hzj := hpos j (by omega)
      rcases le_total (z i * (q : ℝ)) ((p : ℝ) * z j) with hle | hle
      · apply c1 z hz0 hpos
        · exact updF_valid hM hVL hpos hi hj hc1 (edge_of z i j p q hq hzj hle)
        · exact valid_cond_xset hVX _ i j p q hi hj hle
      · apply c2 z hz0 hpos
        · exact updF_valid (updF_inv hM i j _ hc1 |> fun _ => hM) hVL hpos hj hi hc2
            (edge_of z j i q p hp hzi (by linarith))
        · exact valid_cond_xset hVX _ j i q p hj hi (by linarith)

theorem holeStep_sound (D : ℕ) (M X r : ℕ) (H : List (ℕ × ℕ)) (res : ℕ × List (ℕ × ℕ))
    (h : holeStep M X r H = some res) :
    res.2.Sublist H ∧ ((∀ h ∈ H, SemP D h.1 h.2) → SemP D M X) := by
  unfold holeStep at h
  cases H with
  | nil => simp at h
  | cons h0 H' =>
    simp only at h
    cases hb : (Nat.beq M h0.1 && Nat.beq X h0.2)
    · rw [hb] at h; simp at h
    · rw [hb] at h
      simp only [cond_true, Option.some.injEq] at h
      subst h
      simp only [Bool.and_eq_true, Nat.beq_eq] at hb
      refine ⟨List.sublist_cons_self _ _, fun hH => ?_⟩
      have := hH h0 List.mem_cons_self
      rw [hb.1, hb.2]; exact this

theorem stepS_sound (D : ℕ) (hD : 3 ≤ D) (rec : ℕ → ℕ → ℕ → List (ℕ × ℕ) → Res) (hrec : RecOK D rec)
    (M X code : ℕ) (H : List (ℕ × ℕ)) (res : ℕ × List (ℕ × ℕ)) (hM : InvM M)
    (h : stepS D rec M X code H = some res) :
    res.2.Sublist H ∧ ((∀ h ∈ H, SemP D h.1 h.2) → SemP D M X) := by
  unfold stepS at h
  generalize fld code 0 4 = k at h
  cases hk1 : Nat.beq k 1
  · rw [hk1] at h
    simp only [cond_false] at h
    cases hk2 : Nat.beq k 2
    · rw [hk2] at h
      simp only [cond_false] at h
      cases hk3 : Nat.beq k 3
      · rw [hk3] at h; simp at h
      · rw [hk3] at h
        simp only [cond_true] at h
        exact holeStep_sound D M X _ H res h
    · rw [hk2] at h
      simp only [cond_true] at h
      cases hl : leafPS D M X (Nat.land code TMASK) (Nat.shiftRight code 320) with
      | none => rw [hl] at h; simp at h
      | some r2 =>
        rw [hl] at h
        simp only [Option.some.injEq] at h
        subst h
        refine ⟨List.Sublist.refl _, fun _ z hz0 hpos hVL hVX => ?_⟩
        exact leafPS_sound D M X _ _ r2 hM z hz0 hpos hVX hVL hl
  · rw [hk1] at h
    simp only [cond_true] at h
    exact splitStep_sound D rec hrec M X _ _ H res hM h

theorem goS_sound (D : ℕ) (hD : 3 ≤ D) (n : ℕ) : RecOK D (goS D n) := by
  induction n with
  | zero => intro M X c H res _ h; simp [goS] at h
  | succ n ih =>
    intro M X c H res hM h
    exact stepS_sound D hD (goS D n) ih M X c H res hM h

theorem chkS_sem (D : ℕ) (hD : 3 ≤ D) (M X : ℕ) (H : List (ℕ × ℕ)) (code : ℕ) (hM : InvM M)
    (h : chkS D M X H code = true) (hH : ∀ h ∈ H, SemP D h.1 h.2) : SemP D M X := by
  unfold chkS at h
  cases hg : goS D 200 M X code H with
  | none => rw [hg] at h; simp at h
  | some res =>
    exact (goS_sound D hD 200 M X code H res hM hg).2 hH

end Delta5.Packed
