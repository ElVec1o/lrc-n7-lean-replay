import LRSpectrumFull.Delta5.N7K4.Walk
import LRSpectrumFull.Delta5.N7K4S.CCore
import LRSpectrumFull.Delta5.N7K4S.CMeas
import LRSpectrumFull.Delta5.N7K4S.CNest

/-!
# N7K4S.CSem: soundness of the counted leaf and of the extended walker

`leafC_sound`: `leafCOK D M f g ms ns = true` and `z` in the zone `M` give `Hit D z` (Theorem F' of N7K4_SHORT/PROOFS.md:
the nested halving `nestedW` followed by Lemma C).
`goC_sound`, `chkC_sem`, `chkCP_sem`: the walker `goC` (tokens 1, 2, 3, 4) is sound, as `go_sound`.
-/

open CoveringAtInfinity

namespace Delta5.N7K4S.CCore
open Delta5.N7K4

theorem wsR_nonneg (z : ℕ → ℝ) : ∀ (W : List ℕ) (k0 : ℕ),
    (∀ k, k0 ≤ k → k < k0 + W.length → 0 < z k) → 0 ≤ wsR z k0 W := by
  intro W
  induction W with
  | nil => intro k0 _; simp [wsR]
  | cons w W ih =>
    intro k0 hz
    simp only [wsR]
    have h0 : 0 < z k0 := hz k0 le_rfl (by simp)
    have := ih (k0 + 1) (fun k h1 h2 => hz k (by omega) (by simp at h2 ⊢; omega))
    have : (0 : ℝ) ≤ (w : ℝ) / z k0 := by positivity
    linarith

theorem WlN_length (ns : List ℕ) : ∀ g, (WlN ns g).length = g + ns.length := by
  intro g
  induction g with
  | zero => simp [WlN]
  | succ g ih => simp [WlN, ih]; ring

theorem entD_ok {M : Mat} {z : ℕ → ℝ} (hV : Valid M z) {a b : ℕ} (ha : a < 8) (hb : b < 8) :
    eP (entD M a b) = 0 ∨ z a * (eQ (entD M a b) : ℝ) ≤ (eP (entD M a b) : ℝ) * z b := by
  unfold entD
  by_cases hab : a = b
  · subst hab
    rw [Delta5.N7K4.beq_true_of_eq rfl]
    simp only [cond_true, eP_oneE, eQ_oneE]
    right; simp
  · rw [Delta5.N7K4.beq_false_of_ne hab]
    simp only [cond_false]
    exact ent_ok hV ha hb

theorem wsigD_sound {M : Mat} {z : ℕ → ℝ} (hV : Valid M z) (hpos : ∀ k, k ≤ 7 → 0 < z k) (i : ℕ) (hi : i < 8) :
    ∀ (W : List ℕ) (k0 : ℕ), k0 + W.length ≤ 8 → ∀ n d, wsigD M i k0 W = (n, d) → 0 < d →
      z i * wsR z k0 W ≤ (n : ℝ) / d := by
  intro W
  induction W with
  | nil =>
    intro k0 _ n d h hd
    simp only [wsigD, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [wsR]
  | cons w W ih =>
    intro k0 hk n d h hd
    simp only [List.length_cons] at hk
    have hk0 : k0 < 8 := by omega
    unfold wsigD at h
    cases hr : wsigD M i (k0 + 1) W with
    | mk n' d' =>
      rw [hr] at h
      simp only at h
      cases hb : Nat.beq (eP (entD M i k0)) 0
      · rw [hb] at h
        simp only [cond_false, Prod.mk.injEq] at h
        obtain ⟨hn, hdd⟩ := h
        subst hn; subst hdd
        have hpne : eP (entD M i k0) ≠ 0 := by
          intro e; rw [e] at hb; simp at hb
        have hd' : 0 < d' * eQ (entD M i k0) := hd
        have hd1 : 0 < d' := by
          rcases Nat.eq_zero_or_pos d' with h0 | h0
          · rw [h0] at hd'; simp at hd'
          · exact h0
        have hq1 : 0 < eQ (entD M i k0) := by
          rcases Nat.eq_zero_or_pos (eQ (entD M i k0)) with h0 | h0
          · rw [h0] at hd'; simp at hd'
          · exact h0
        have ihh := ih (k0 + 1) (by omega) n' d' hr hd1
        have hzk : 0 < z k0 := hpos k0 (by omega)
        have hok := entD_ok hV hi hk0
        rcases hok with hok | hok
        · exact absurd hok hpne
        set p := eP (entD M i k0) with hp
        set q := eQ (entD M i k0) with hq
        have hq' : (0 : ℝ) < q := by exact_mod_cast hq1
        have hd'' : (0 : ℝ) < d' := by exact_mod_cast hd1
        have hzi : 0 < z i := hpos i (by omega)
        have h1 : z i / z k0 ≤ (p : ℝ) / q := by
          rw [div_le_div_iff₀ hzk hq']; linarith
        have h2 : z i * ((w : ℝ) / z k0) ≤ (w : ℝ) * ((p : ℝ) / q) := by
          rw [← mul_div_assoc, mul_comm (z i), mul_div_assoc]
          exact mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
        calc z i * ((w : ℝ) / z k0 + wsR z (k0 + 1) W)
            = z i * ((w : ℝ) / z k0) + z i * wsR z (k0 + 1) W := by ring
          _ ≤ (w : ℝ) * ((p : ℝ) / q) + (n' : ℝ) / d' := add_le_add h2 ihh
          _ = ((n' * q + w * p * d' : ℕ) : ℝ) / ((d' * q : ℕ) : ℝ) := by
              push_cast; field_simp; ring
      · rw [hb] at h
        simp only [cond_true, Prod.mk.injEq] at h
        obtain ⟨_, hdd⟩ := h
        subst hdd; omega

/-- the nested requirement equals the weighted sum -/
theorem NNw_eq (z : ℕ → ℝ) (D : ℕ) (hD : 0 < D) (ns : List ℕ) :
    ∀ g k0, NNw (1 / (D : ℝ)) (fun k => 2 * (1 / (D : ℝ)) * wsR z k ns) z g k0 = wsR z k0 (WlN ns g) / (D : ℝ) := by
  intro g
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  induction g with
  | zero =>
    intro k0
    simp only [NNw, WlN]
    rw [wsR_map2]
    field_simp
  | succ g ih =>
    intro k0
    simp only [NNw, WlN, wsR]
    rw [ih, wsR_map2]
    push_cast
    field_simp

theorem capsN_sound (D : ℕ) (hD : 3 ≤ D) (ns : List ℕ) {M : Mat} {z : ℕ → ℝ} (hV : Valid M z)
    (hpos : ∀ k, k ≤ 7 → 0 < z k) :
    ∀ (g k0 : ℕ), k0 + g + ns.length ≤ 8 → capsOKN D M ns g k0 = true →
      CapsW (1 / (D : ℝ)) (fun k => 2 * (1 / (D : ℝ)) * wsR z k ns) z true g k0 := by
  intro g
  have hD' : (0 : ℝ) < D := by exact_mod_cast (by omega : 0 < D)
  have hD2 : ((D - 2 : ℕ) : ℝ) = (D : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; simp
  induction g with
  | zero => intro k0 _ _; trivial
  | succ g ih =>
    intro k0 hk h
    simp only [capsOKN, Bool.and_eq_true] at h
    obtain ⟨hh, hrest⟩ := h
    refine ⟨?_, ih (k0 + 1) (by omega) hrest⟩
    cases hw : wsig M k0 (k0 + 1) (WlN ns g) with
    | mk n d =>
      rw [hw] at hh
      simp only [Bool.and_eq_true, Nat.blt_eq] at hh
      obtain ⟨hd, hrel⟩ := hh
      have hlen := WlN_length ns g
      have hW := wsig_sound hV hpos k0 (by omega) (WlN ns g) (k0 + 1) (by omega) n d hw hd
      have hrR : (n : ℝ) < ((D : ℝ) - 2) * d := by
        have : n < (D - 2) * d := hrel
        have h2 : ((n : ℕ) : ℝ) < (((D - 2) * d : ℕ) : ℝ) := by exact_mod_cast this
        push_cast at h2; rw [hD2] at h2; exact h2
      have hd' : (0 : ℝ) < d := by exact_mod_cast hd
      have hzk : 0 < z k0 := hpos k0 (by omega)
      have s1 : (n : ℝ) / d < ((D : ℝ) - 2) := by
        rw [div_lt_iff₀ hd']; linarith
      have s2 : z k0 * wsR z (k0 + 1) (WlN ns g) < ((D : ℝ) - 2) := lt_of_le_of_lt hW s1
      show Delta5.N7K4.Rel true _ _
      rw [NNw_eq z D (by omega) ns]
      simp only [Delta5.N7K4.Rel, if_true]
      rw [div_lt_div_iff₀ hD' hzk]
      have e4 : (1 - 2 * (1 / (D : ℝ))) * (D : ℝ) = (D : ℝ) - 2 := by field_simp
      nlinarith

theorem leafC_sound (D : ℕ) (hD : 3 ≤ D) (M : Mat) (f g : ℕ) (ms ns : List ℕ) (z : ℕ → ℝ)
    (hz0 : z 0 = 1) (hpos : ∀ k, k ≤ 7 → 0 < z k) (hV : Valid M z)
    (h : leafCOK D M f g ms ns = true) : Hit D z := by
  unfold leafCOK at h
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hf, hgf⟩, hlen⟩, hn1⟩, hm0⟩, hrows⟩, hcaps⟩, hc2⟩ := h
  have hlen' : ns.length = f - g := Nat.eq_of_beq_eq_true hlen
  set s := 7 - f with hs
  have hD1 : 1 ≤ D := by omega
  have hD' : (3 : ℝ) ≤ D := by exact_mod_cast hD
  have hDpos : (0 : ℝ) < D := by linarith
  have hδ0 : 0 < 1 / (D : ℝ) := by positivity
  have hδ1 : 2 * (1 / (D : ℝ)) < 1 := by
    rw [mul_one_div, div_lt_one (by linarith)]; linarith
  have hWlen : (WlN ns g).length = f := by rw [WlN_length]; omega
  have hrow := fun i (hi : i ≤ s) => row_sound D 1 hD1 Nat.one_pos true hV hpos ms (WlN ns g) s i
    (by omega) hi (allLt_sound hrows i (by omega))
  -- extremal indices
  have hne : (Finset.range (s + 1)).Nonempty := ⟨0, by simp⟩
  obtain ⟨ja, hja, hjamax⟩ := Finset.exists_max_image (Finset.range (s + 1))
    (fun j => ((lgetN ms j : ℝ) + 1 / (D : ℝ)) / z j) hne
  obtain ⟨ib, hib, hibmin⟩ := Finset.exists_min_image (Finset.range (s + 1))
    (fun i => ((lgetN ms i : ℝ) + 1 - 1 / (D : ℝ)) / z i) hne
  simp only [Finset.mem_range] at hja hib
  set A := ((lgetN ms ja : ℝ) + 1 / (D : ℝ)) / z ja with hA
  set B := ((lgetN ms ib : ℝ) + 1 - 1 / (D : ℝ)) / z ib with hB
  have hrel := hrow ib (by omega) ja (by omega)
  set Bf : ℕ → ℝ := fun k => 2 * (1 / (D : ℝ)) * wsR z k ns with hBf
  have hrelNN : Delta5.N7K4.Rel true (NNw (1 / (D : ℝ)) Bf z g (s + 1)) (B - A) := by
    rw [hBf, NNw_eq z D (by omega) ns]
    simp only [Delta5.N7K4.Rel, if_true] at hrel ⊢
    simp only [Nat.cast_one, mul_one] at hrel
    linarith
  have hzpos : ∀ k, s + 1 ≤ k → k < s + 1 + g + ns.length → 0 < z k := fun k h1 h2 => hpos k (by omega)
  have hB0 : (∀ k, s + 1 + g ≤ k → k < s + 1 + g + ns.length → 0 < z k) → 0 ≤ Bf (s + 1 + g) := by
    intro hz'
    simp only [hBf]
    have := wsR_nonneg z ns (s + 1 + g) (fun k h1 h2 => hz' k h1 h2)
    positivity
  have hAB : A ≤ B := by
    have hnn := NNw_nonneg (1 / (D : ℝ)) Bf z ns.length (s + 1 + g) hδ0.le hB0 g (s + 1) (by omega) hzpos
    have := hrelNN.le; linarith
  have hcapsS := capsN_sound D hD ns hV hpos g (s + 1) (by omega) hcaps
  -- the counted base
  have hbase : ∀ A' B', (∀ k, s + 1 + g ≤ k → k < s + 1 + g + ns.length → 0 < z k) → A' ≤ B' →
      Delta5.N7K4.Rel true (Bf (s + 1 + g)) (B' - A') →
      ∃ t, A' ≤ t ∧ t ≤ B' ∧ ∀ k, s + 1 + g ≤ k → k < s + 1 + g + ns.length → Gd (1 / (D : ℝ)) (t * z k) := by
    intro A' B' hzz hAB' hrel'
    simp only [Delta5.N7K4.Rel, if_true, hBf] at hrel'
    refine lemC hδ0 hδ1 z ns (s + 1 + g) hzz ?_ A' B' hAB' hrel'
    intro idx hidx
    have hc := allLt_sound hc2 idx (by omega)
    unfold c2row at hc
    cases hw : wsigD M (7 - f + g + 1 + idx) (7 - f + g + 1) ns with
    | mk n d =>
      rw [hw] at hc
      simp only [Bool.and_eq_true, Nat.blt_eq] at hc
      obtain ⟨hd, hlt⟩ := hc
      have hW := wsigD_sound hV hpos (7 - f + g + 1 + idx) (by omega) ns (7 - f + g + 1) (by omega) n d hw hd
      have hd' : (0 : ℝ) < d := by exact_mod_cast hd
      have hlt' : (2 * (n : ℝ)) < (D : ℝ) * (lgetN ns idx : ℝ) * d := by exact_mod_cast hlt
      have hs1 : (n : ℝ) / d * 2 < (D : ℝ) * (lgetN ns idx : ℝ) := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ hd']; linarith
      have hw0 : 0 ≤ wsR z (s + 1 + g) ns := wsR_nonneg z ns _ hzz
      have e : s + 1 + g = 7 - f + g + 1 := by omega
      have e2 : s + 1 + g + idx = 7 - f + g + 1 + idx := by omega
      rw [e2]
      rw [e] at hw0 ⊢
      have : 2 * (1 / (D : ℝ)) * wsR z (7 - f + g + 1) ns * z (7 - f + g + 1 + idx)
          = (2 / (D : ℝ)) * (z (7 - f + g + 1 + idx) * wsR z (7 - f + g + 1) ns) := by ring
      rw [this]
      calc (2 / (D : ℝ)) * (z (7 - f + g + 1 + idx) * wsR z (7 - f + g + 1) ns)
          ≤ (2 / (D : ℝ)) * ((n : ℝ) / d) := by
            apply mul_le_mul_of_nonneg_left hW (by positivity)
        _ < (lgetN ns idx : ℝ) := by
            rw [div_mul_eq_mul_div, div_lt_iff₀ hDpos]; nlinarith
  obtain ⟨t, htA, htB, htG⟩ := nestedW (1 / (D : ℝ)) Bf z true ns.length (s + 1 + g) hδ0 hδ1 hB0 hbase g
    (s + 1) A B (by omega) hzpos hcapsS hAB hrelNN
  have hz0' : 0 < z 0 := hpos 0 (by omega)
  have hm0R : (lgetN ms 0 : ℝ) + 1 ≤ 2 := by exact_mod_cast hm0
  have hAj : ∀ j, j ≤ s → ((lgetN ms j : ℝ) + 1 / (D : ℝ)) ≤ t * z j := by
    intro j hj
    have h1 := hjamax j (Finset.mem_range.2 (by omega))
    simp only at h1
    have hzj : 0 < z j := hpos j (by omega)
    have : ((lgetN ms j : ℝ) + 1 / (D : ℝ)) / z j ≤ t := le_trans h1 htA
    rwa [div_le_iff₀ hzj] at this
  have hBj : ∀ j, j ≤ s → t * z j ≤ (lgetN ms j : ℝ) + 1 - 1 / (D : ℝ) := by
    intro j hj
    have h1 := hibmin j (Finset.mem_range.2 (by omega))
    simp only at h1
    have hzj : 0 < z j := hpos j (by omega)
    have : t ≤ ((lgetN ms j : ℝ) + 1 - 1 / (D : ℝ)) / z j := le_trans htB h1
    rwa [le_div_iff₀ hzj] at this
  refine ⟨t, ⟨lgetN ms 0, hm0, ?_, ?_⟩, ?_⟩
  · have := hAj 0 (by omega); rwa [hz0, mul_one] at this
  · have := hBj 0 (by omega); rwa [hz0, mul_one] at this
  · intro i hi
    by_cases his : i ≤ s
    · exact ⟨lgetN ms i, hAj i his, hBj i his⟩
    · have ht0 : 0 ≤ t := by
        have := hAj 0 (by omega)
        rw [hz0, mul_one] at this
        have : (0 : ℝ) ≤ (lgetN ms 0 : ℝ) := Nat.cast_nonneg _
        linarith
      apply mem_K_of_le_nd (mul_nonneg ht0 (hpos i hi).le)
      exact htG i (by omega) (by omega)

theorem goC_sound (D : ℕ) (hD : 3 ≤ D) :
    ∀ n M s H s' H', goC D n M s H = some (s', H') →
      H'.Sublist H ∧ ((∀ h ∈ H, Sem D h) → Sem D M) := by
  intro n
  induction n with
  | zero => intro M s H s' H' h; simp [goC] at h
  | succ n ih =>
    intro M s H s' H' h
    unfold goC at h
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
    · -- leaf (token 2)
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
    · -- counted leaf (token 4)
      rename_i f g r
      cases hl : leafCOK D M f g (r.take (8 - f)) ((r.drop (8 - f)).take (f - g))
      · rw [hl] at h; simp at h
      · rw [hl] at h
        simp only [cond_true, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨_, rfl⟩ := h
        exact ⟨List.Sublist.refl _, fun _ z hz0 hpos hV => leafC_sound D hD M f g _ _ z hz0 hpos hV hl⟩
    · simp at h

theorem chkC_sound (D : ℕ) (hD : 3 ≤ D) (M : Mat) (H : List Mat) (s : List ℕ)
    (h : chkC D M H s = true) (hH : ∀ h ∈ H, Sem D h) : Sem D M := by
  unfold chkC at h
  split at h
  · rename_i hg
    exact (goC_sound D hD _ _ _ _ _ _ hg).2 hH
  · simp at h

theorem chkCP_sem (D : ℕ) (hD : 3 ≤ D) (M : Mat) (H : List Mat) (code n : ℕ)
    (h : chkCP D M H code n = true) (hH : AllSem D H) : Sem D M :=
  chkC_sound D hD M H _ h (allSem_mem D H hH)

end Delta5.N7K4S.CCore
