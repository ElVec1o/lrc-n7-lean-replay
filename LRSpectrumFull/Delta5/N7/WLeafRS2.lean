import Mathlib
import LRSpectrumFull.Delta5.N7.WLeafRS1

/-!
# N7.WLeafRS2: `walk_loop_soundR` and `runChunkR4_sound` (K7_AB_LEAN, 2026-12-27)

WRITTEN, NOT COMPILED.  The induction of `walk_loop_sound2` (WLeafQ2N) for the walker `walkR`/`loopR` of `WLeafR.lean`, with the extra
parameter `K` (lemma stack) and the invariant `KOK p T K`.

New cases against `walk_loop_sound2`:
* token `6` (lemma), in `walkR` and in `loopR`: `lemR_ok`;
* cuts (`2`, `5`): the lemma stack `K` is passed unchanged to the child and to the continuation; `kok_cut`;
* leaf flag `4`: `leafRAux_sound`;
* leaf flag `5`: empty cell, `fkQ_empty`, the output list is `[]`.
Conclusion identical to `runChunkQ4_sound`.
-/

namespace Delta5.N7acc.Q
open Delta5.N7acc

set_option maxHeartbeats 1000000 in
theorem walk_loop_soundR (H : Hdr) (p : Par) (hp : PF p) (rd : List ℕ → Option (ℕ × ℕ × List ℕ))
    (hrd : RdSound H p rd) (fuel : ℕ) :
    (∀ ts T K ts', ValidT p T → KOK p T K → walkR rd p fuel ts T K = some ts' →
        ∃ os : List OQ, SemQ p T os ∧ ∀ o ∈ os, OQok H o) ∧
    (∀ FT nfs fs cm T K last ts ts', FTok p FT nfs fs →
        (∃ ts0 wt ts1, readWit H ts0 = some (wt, ts1) ∧ fs = wt.fs H.nv) →
        ValidT p T → KOK p T K →
        (∀ j < nfs, cm.testBit j = true → ∀ x, Box x → CellT p T x → 0 ≤ evalRow (p.L - 1) (fs.getD j []) x) →
        (∀ Tb f, last = some (Tb, f) → ValidT p Tb ∧ ValidRow p f ∧ T = cutRow p Tb f) →
        loopR rd p fuel FT nfs T K cm last ts = some ts' →
        ∃ os : List OQ, SemQ p T os ∧ ∀ o ∈ os, OQok H o) := by
  induction fuel with
  | zero =>
    refine ⟨?_, ?_⟩
    · intro ts T K ts' _ _ h; unfold walkR at h; simp at h
    · intro FT nfs fs cm T K last ts ts' _ _ _ _ _ _ h; unfold loopR at h; simp at h
  | succ fuel ih =>
    obtain ⟨ihw, ihl⟩ := ih
    refine ⟨?_, ?_⟩
    · -- walkR
      intro ts T K ts' hT hK h
      cases ts with
      | nil => unfold walkR at h; simp at h
      | cons t ts =>
        unfold walkR at h
        by_cases ht6 : t = 6
        · rw [if_pos ht6] at h
          cases ts with
          | nil => simp at h
          | cons Hl ts1 =>
            simp only [] at h
            cases hl : lemR p T K Hl with
            | none => rw [hl] at h; simp at h
            | some K' =>
              rw [hl] at h
              simp only [] at h
              exact ihw ts1 T K' ts' hT (lemR_ok p hp T K Hl K' hT hK hl) h
        · rw [if_neg ht6] at h
          by_cases ht4 : t = 4
          · rw [if_pos ht4] at h
            cases ts with
            | nil => simp at h
            | cons id ts1 =>
              refine ⟨[OQ.hole T id], ?_, by simp [OQok]⟩
              intro x hx hc
              exact ⟨OQ.hole T id, by simp, hc⟩
          · rw [if_neg ht4] at h
            by_cases ht1 : t = 1
            · rw [if_pos ht1] at h
              cases hr : rd ts with
              | none => rw [hr] at h; simp at h
              | some r =>
                obtain ⟨FT, nfs, ts1⟩ := r
                rw [hr] at h
                simp only [] at h
                obtain ⟨wt, hrw, hft⟩ := hrd ts FT nfs ts1 hr
                exact ihl FT nfs _ 0 T K none ts1 ts' hft ⟨ts, wt, ts1, hrw, rfl⟩ hT hK
                  (by intro j _ hb; simp at hb) (by intro Tb f hlast; simp at hlast) h
            · rw [if_neg ht1] at h; simp at h
    · -- loopR
      intro FT nfs fs cm T K last ts ts' hft hfw hT hK hcm hlast h
      cases ts with
      | nil => unfold loopR at h; simp at h
      | cons t ts =>
        unfold loopR at h
        by_cases ht6 : t = 6
        · rw [if_pos ht6] at h
          cases ts with
          | nil => simp at h
          | cons Hl ts1 =>
            simp only [] at h
            cases hl : lemR p T K Hl with
            | none => rw [hl] at h; simp at h
            | some K' =>
              rw [hl] at h
              simp only [] at h
              exact ihl FT nfs fs cm T K' last ts1 ts' hft hfw hT (lemR_ok p hp T K Hl K' hT hK hl) hcm hlast h
        · rw [if_neg ht6] at h
          by_cases ht2 : t = 2
          · rw [if_pos ht2] at h
            cases ts with
            | nil => simp at h
            | cons idx ts1 =>
              simp only [] at h
              by_cases hidx : Nat.blt idx nfs = true
              · rw [if_pos hidx] at h
                have hidx' : idx < nfs := Nat.blt_eq ▸ hidx
                obtain ⟨he, hvr, hdec, hdecm⟩ := ftok_facet p hp hft idx hidx'
                have hfl := hvr.2.2
                by_cases hok : (rowOKQ p (facetQ p FT idx) && rowOKQ p (negRowQ p (facetQ p FT idx))) = true
                · rw [if_pos hok] at h
                  have hok2 : rowOKQ p (negRowQ p (facetQ p FT idx)) = true := by
                    simp only [Bool.and_eq_true] at hok; exact hok.2
                  obtain ⟨hvn, hevn⟩ := negRow_sem p hp _ hfl hok2
                  cases hch : walkR rd p fuel ts1 (cutRow p T (negRowQ p (facetQ p FT idx))) K with
                  | none => rw [hch] at h; simp at h
                  | some ts2 =>
                    rw [hch] at h
                    simp only [] at h
                    obtain ⟨os1, hs1, hok1⟩ := ihw ts1 _ K ts2 (validT_cut p hp T _ hT hvn)
                      (kok_cut p hp T K _ hvn hK) hch
                    have hT' := validT_cut p hp T _ hT hvr
                    have hK' := kok_cut p hp T K _ hvr hK
                    have hcm' : ∀ j < nfs, (Nat.lor cm (Nat.shiftLeft 1 idx)).testBit j = true → ∀ x, Box x →
                        CellT p (cutRow p T (facetQ p FT idx)) x → 0 ≤ evalRow (p.L - 1) (fs.getD j []) x := by
                      intro j hj hb x hx hcell
                      rw [testBit_cm_update] at hb
                      have hcl := (cellT_cut p hp T _ hvr x).1 hcell
                      rcases hb with hb | rfl
                      · exact hcm j hj hb x hx hcl.1
                      · have := hcl.2
                        rw [hdec] at this; exact this
                    have hlast'' : ∀ Tb f, (some (T, facetQ p FT idx) : Option (ℕ × ℕ)) = some (Tb, f) →
                        ValidT p Tb ∧ ValidRow p f ∧ cutRow p T (facetQ p FT idx) = cutRow p Tb f := by
                      intro Tb f hl
                      simp only [Option.some.injEq, Prod.mk.injEq] at hl
                      obtain ⟨rfl, rfl⟩ := hl
                      exact ⟨hT, hvr, rfl⟩
                    obtain ⟨os2, hs2, hok2'⟩ := ihl FT nfs fs _ _ K _ ts2 ts' hft hfw hT' hK' hcm' hlast'' h
                    refine ⟨os1 ++ os2, semQ_split p hp T _ _ hvr hvn hevn os1 os2 hs1 hs2, ?_⟩
                    intro o ho
                    rcases List.mem_append.1 ho with h1 | h1
                    · exact hok1 o h1
                    · exact hok2' o h1
                · rw [if_neg hok] at h; simp at h
              · rw [if_neg hidx] at h; simp at h
          · rw [if_neg ht2] at h
            by_cases ht5 : t = 5
            · rw [if_pos ht5] at h
              match ts, h with
              | idx :: F :: ts1, h =>
                simp only [] at h
                by_cases hidx : Nat.blt idx nfs = true
                · rw [if_pos hidx] at h
                  have hidx' : idx < nfs := Nat.blt_eq ▸ hidx
                  obtain ⟨he, hvr, hdec, hdecm⟩ := ftok_facet p hp hft idx hidx'
                  by_cases hok : (rowOKQ p (facetQ p FT idx) && fkQ p T (Nat.mod (facetQ p FT idx) p.XL) F) = true
                  · rw [if_pos hok] at h
                    have hk : fkQ p T (Nat.mod (facetQ p FT idx) p.XL) F = true := by
                      simp only [Bool.and_eq_true] at hok; exact hok.2
                    have hfact := fkQ_sound p hp T _ F hT hk
                    have hT' := validT_cut p hp T _ hT hvr
                    have hK' := kok_cut p hp T K _ hvr hK
                    have hcm' : ∀ j < nfs, (Nat.lor cm (Nat.shiftLeft 1 idx)).testBit j = true → ∀ x, Box x →
                        CellT p (cutRow p T (facetQ p FT idx)) x → 0 ≤ evalRow (p.L - 1) (fs.getD j []) x := by
                      intro j hj hb x hx hcell
                      rw [testBit_cm_update] at hb
                      have hcl := (cellT_cut p hp T _ hvr x).1 hcell
                      rcases hb with hb | rfl
                      · exact hcm j hj hb x hx hcl.1
                      · have := hcl.2
                        rw [hdec] at this; exact this
                    have hlast'' : ∀ Tb f, (some (T, facetQ p FT idx) : Option (ℕ × ℕ)) = some (Tb, f) →
                        ValidT p Tb ∧ ValidRow p f ∧ cutRow p T (facetQ p FT idx) = cutRow p Tb f := by
                      intro Tb f hl
                      simp only [Option.some.injEq, Prod.mk.injEq] at hl
                      obtain ⟨rfl, rfl⟩ := hl
                      exact ⟨hT, hvr, rfl⟩
                    obtain ⟨os2, hs2, hok2'⟩ := ihl FT nfs fs _ _ K _ ts1 ts' hft hfw hT' hK' hcm' hlast'' h
                    refine ⟨os2, ?_, hok2'⟩
                    intro x hx hc
                    have hge : 0 ≤ evalRow (p.L - 1) (decRow p (facetQ p FT idx)) x := by
                      have := hfact x hx hc
                      rw [hdecm] at this; rw [hdec]; exact this
                    exact hs2 x hx ((cellT_cut p hp T _ hvr x).2 ⟨hc, hge⟩)
                  · rw [if_neg hok] at h; simp at h
                · rw [if_neg hidx] at h; simp at h
              | [], h => simp at h
              | [_], h => simp at h
            · rw [if_neg ht5] at h
              by_cases ht3 : t = 3
              · rw [if_pos ht3] at h
                cases ts with
                | nil => simp at h
                | cons flag ts1 =>
                  simp only [] at h
                  by_cases hf0 : flag = 0
                  · rw [if_pos hf0, leafQ_eq'] at h
                    have hl := leafAux2_sound p hp FT nfs fs hft T cm hT hcm nfs 0 ts1 ts' h (by omega)
                    refine ⟨[OQ.leaf fs], ?_, ?_⟩
                    · intro x hx hc
                      refine ⟨OQ.leaf fs, by simp, ?_⟩
                      intro f hf
                      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hf
                      have := hl x hx hc j (Nat.zero_le _) (by rw [hft.len] at *; omega)
                      rw [List.getD_eq_getElem _ _ hj] at this
                      exact this
                    · intro o ho
                      simp only [List.mem_singleton] at ho
                      subst ho
                      exact hfw
                  · rw [if_neg hf0] at h
                    by_cases hf4 : flag = 4
                    · -- the lemma leaf
                      rw [if_pos hf4] at h
                      cases ts1 with
                      | nil => simp at h
                      | cons SL ts2 =>
                        simp only [] at h
                        by_cases hlf : leafRAux p K FT cm nfs 0 (Nat.shiftRight SL 32) = true
                        · rw [if_pos hlf] at h
                          have hl := leafRAux_sound p hp FT nfs fs hft T cm hT K hK hcm nfs 0 _ hlf (by omega)
                          refine ⟨[OQ.leaf fs], ?_, ?_⟩
                          · intro x hx hc
                            refine ⟨OQ.leaf fs, by simp, ?_⟩
                            intro f hf
                            obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hf
                            have hlen := hft.len
                            have := hl x hx hc j (Nat.zero_le _) (by omega)
                            rw [List.getD_eq_getElem _ _ hj] at this
                            exact this
                          · intro o ho
                            simp only [List.mem_singleton] at ho
                            subst ho
                            exact hfw
                        · rw [if_neg hlf] at h; simp at h
                    · rw [if_neg hf4] at h
                      by_cases hf5 : flag = 5
                      · -- empty cell
                        rw [if_pos hf5] at h
                        cases ts1 with
                        | nil => simp at h
                        | cons F ts2 =>
                          simp only [] at h
                          by_cases hk : (Nat.beq (Nat.mod F 4) 2 && fkQ p T 0 F) = true
                          · rw [if_pos hk] at h
                            simp only [Bool.and_eq_true, Nat.beq_eq] at hk
                            refine ⟨[], ?_, by simp⟩
                            intro x hx hc
                            exact (fkQ_empty p hp T F hT hk.1 hk.2 x hx hc).elim
                          · rw [if_neg hk] at h; simp at h
                      · rw [if_neg hf5] at h
                        by_cases hf1 : flag = 1
                        · rw [if_pos hf1] at h
                          cases hlast' : last with
                          | none => rw [hlast'] at h; simp at h
                          | some r =>
                            obtain ⟨Tb, l⟩ := r
                            rw [hlast'] at h
                            cases ts1 with
                            | nil => simp at h
                            | cons F ts2 =>
                              simp only [] at h
                              by_cases hk : fkQ p Tb (Nat.sub p.b2ones (Nat.mod l p.XL)) F = true
                              · rw [if_pos hk] at h
                                simp only [Option.some.injEq] at h
                                subst h
                                obtain ⟨hTb, hvl, hTeq⟩ := hlast Tb l hlast'
                                refine ⟨[OQ.degen (decRow p l)], ?_, by simp [OQok]⟩
                                intro x hx hc
                                refine ⟨OQ.degen (decRow p l), by simp, ?_⟩
                                rw [hTeq] at hc
                                have hcl := (cellT_cut p hp Tb l hvl x).1 hc
                                have hs := fkQ_sound p hp Tb _ F hTb hk x hx hcl.1
                                have e1 := negG_eval p hp l hvl.2.2 x
                                have hmod : Nat.sub p.b2ones (Nat.mod l p.XL) = p.b2ones - l % p.XL := rfl
                                rw [hmod, e1] at hs
                                show evalRow (p.L - 1) (decRow p l) x = 0
                                linarith [hcl.2]
                              · rw [if_neg hk] at h; simp at h
                        · rw [if_neg hf1] at h
                          by_cases hf2 : flag = 2
                          · rw [if_pos hf2] at h
                            exact ihw ts1 T K ts' hT hK h
                          · rw [if_neg hf2] at h; simp at h
              · rw [if_neg ht3] at h; simp at h

/-- the final soundness theorem for any reader `rd` with `RdSound` -/
theorem runChunkR_sound (H : Hdr) (p : Par) (hp : PF p) (rd : List ℕ → Option (ℕ × ℕ × List ℕ))
    (hrd : RdSound H p rd) (fuel : ℕ) (toks : List ℕ) (T0 n0 : ℕ) (h : runChunkR rd p fuel toks T0 n0 = true) :
    ∃ os : List OQ, (∀ x, Box x → Cell (p.L - 1) (rowsOf p T0 n0) x → ∃ o ∈ os, OQholds p o x) ∧
      (∀ o ∈ os, OQok H o) := by
  unfold runChunkR at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨htab, hw⟩ := h
  cases hwk : walkR rd p fuel toks T0 0 with
  | none => rw [hwk] at hw; simp at hw
  | some ts' =>
    rw [hwk] at hw
    cases ts' with
    | cons a b => simp at hw
    | nil =>
      obtain ⟨os, hs, hok⟩ := (walk_loop_soundR H p hp rd hrd fuel).1 toks T0 0 [] (tableOK_valid p hp T0 n0 htab)
        (kok_zero p T0) hwk
      refine ⟨os, ?_, hok⟩
      intro x hx hc
      exact hs x hx ((cellT_iff_rows p hp T0 n0 htab x).2 hc)

/-- the executable lemma-leaf checker with the VERIFIED hybrid reader (`runChunkR4` of `WLeafR.lean`); same conclusion as `runChunkQ4_sound` -/
theorem runChunkR4_sound (H : Hdr) (W L BE MB IB : ℕ) (hok : parOK (mkPar W L BE MB IB) = true)
    (fuel : ℕ) (toks : List ℕ) (T0 n0 : ℕ) (h : runChunkR4 H (mkPar W L BE MB IB) fuel toks T0 n0 = true) :
    ∃ os : List OQ, (∀ x, Box x → Cell ((mkPar W L BE MB IB).L - 1) (rowsOf (mkPar W L BE MB IB) T0 n0) x →
        ∃ o ∈ os, OQholds (mkPar W L BE MB IB) o x) ∧ (∀ o ∈ os, OQok H o) := by
  have hp := pf_mk W L BE MB IB hok
  exact runChunkR_sound H _ hp _ (rdSound_readWitQ3 H _ hp) fuel toks T0 n0 h

end Delta5.N7acc.Q

#print axioms Delta5.N7acc.Q.walk_loop_soundR
#print axioms Delta5.N7acc.Q.runChunkR_sound
#print axioms Delta5.N7acc.Q.runChunkR4_sound
