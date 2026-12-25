import LRSpectrumFull.Delta5.N7K4.Leaf3

/-!
# N7K4.Walk: soundness of the stream walker and of `chk`
-/

open CoveringAtInfinity

namespace Delta5.N7K4

/-- semantic content of a zone matrix -/
def Sem (D : ℕ) (M : Mat) : Prop :=
  ∀ z : ℕ → ℝ, z 0 = 1 → (∀ k, k ≤ 7 → 0 < z k) → Valid M z → Hit D z

theorem go_sound (D : ℕ) (hD : 3 ≤ D) :
    ∀ n M s H s' H', go D n M s H = some (s', H') →
      H'.Sublist H ∧ ((∀ h ∈ H, Sem D h) → Sem D M) := by
  intro n
  induction n with
  | zero => intro M s H s' H' h; simp [go] at h
  | succ n ih =>
    intro M s H s' H' h
    unfold go at h
    split at h
    · -- split node
      rename_i i j p q c1 r1
      by_cases hc : (Nat.blt 0 p && Nat.blt 0 q && Nat.blt i 8 && Nat.blt j 8) = true
      · rw [hc] at h
        simp only [cond_true] at h
        simp only [Bool.and_eq_true, Nat.blt_eq] at hc
        obtain ⟨⟨⟨_, _⟩, hi⟩, hj⟩ := hc
        split at h
        · rename_i c2 r3 hdrop
          split at h
          · rename_i s2 H2 hfirst
            obtain ⟨hs1, hsem1⟩ := ih _ _ _ _ _ hfirst
            obtain ⟨hs2, hsem2⟩ := ih _ _ _ _ _ h
            refine ⟨hs2.trans hs1, fun hH => ?_⟩
            intro z hz0 hpos hVM
            have hc1 := hsem1 hH
            have hc2 := hsem2 (fun x hx => hH x (hs1.subset hx))
            rcases le_total (z i * (q : ℝ)) ((p : ℝ) * z j) with hle | hle
            · apply hc1 z hz0 hpos
              exact valid_applyIdx hVM hi hj (redE_ok z i j p q hle) _ M hVM
            · apply hc2 z hz0 hpos
              exact valid_applyIdx hVM hj hi (redE_ok z j i q p (by linarith)) _ M hVM
          · simp at h
        · simp at h
      · have : (Nat.blt 0 p && Nat.blt 0 q && Nat.blt i 8 && Nat.blt j 8) = false := by
          cases hh : (Nat.blt 0 p && Nat.blt 0 q && Nat.blt i 8 && Nat.blt j 8)
          · rfl
          · exact absurd hh hc
        rw [this] at h; simp at h
    · -- leaf
      rename_i f g r
      cases hl : leafOK D M f g (r.take (8 - f))
      · rw [hl] at h; simp at h
      · rw [hl] at h
        simp only [cond_true, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨_, rfl⟩ := h
        exact ⟨List.Sublist.refl _, fun _ z hz0 hpos hV => leaf_sound D hD M f g _ z hz0 hpos hV hl⟩
    · -- hole
      rename_i r
      split at h
      · rename_i h0 H0
        by_cases hM : M = h0
        · rw [if_pos hM] at h
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨_, rfl⟩ := h
          refine ⟨List.sublist_cons_self _ _, fun hH => ?_⟩
          have := hH h0 (List.mem_cons_self)
          rw [hM]; exact this
        · rw [if_neg hM] at h; simp at h
      · simp at h
    · simp at h

theorem chk_sound (D : ℕ) (hD : 3 ≤ D) (M : Mat) (H : List Mat) (s : List ℕ)
    (h : chk D M H s = true) (hH : ∀ h ∈ H, Sem D h) : Sem D M := by
  unfold chk at h
  split at h
  · rename_i hg
    exact (go_sound D hD _ _ _ _ _ _ hg).2 hH
  · simp at h

/-- all matrices of a list are sound; used for the hole lists -/
def AllSem (D : ℕ) : List Mat → Prop
  | [] => True
  | h :: t => Sem D h ∧ AllSem D t

theorem allSem_mem (D : ℕ) : ∀ (H : List Mat), AllSem D H → ∀ h ∈ H, Sem D h := by
  intro H
  induction H with
  | nil => intro _ h hh; simp at hh
  | cons a t ih =>
    intro hA h hh
    rcases List.mem_cons.1 hh with rfl | hh
    · exact hA.1
    · exact ih hA.2 h hh

theorem three_le_nine : 3 ≤ 9 := by norm_num

theorem chk_sem (D : ℕ) (hD : 3 ≤ D) (M : Mat) (H : List Mat) (s : List ℕ)
    (h : chk D M H s = true) (hH : AllSem D H) : Sem D M :=
  chk_sound D hD M H s h (allSem_mem D H hH)

end Delta5.N7K4
