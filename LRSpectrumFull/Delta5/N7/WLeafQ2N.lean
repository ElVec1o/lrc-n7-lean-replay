import Mathlib
import LRSpectrumFull.Delta5.N7.WLeafQ2M

/-!
# N7.WLeafQ2N: `walk_loop_sound2` (LEAN_WLEAFQ2, 2026-12-26)
-/

namespace Delta5.N7acc.Q
open Delta5.N7acc

lemma semQ_split (p : Par) (hp : PF p) (T f nf : ℕ) (hf : ValidRow p f) (hnf : ValidRow p nf)
    (hneg : ∀ x, evalRow (p.L - 1) (decRow p nf) x = - evalRow (p.L - 1) (decRow p f) x)
    (os1 os2 : List OQ) (h1 : SemQ p (cutRow p T nf) os1) (h2 : SemQ p (cutRow p T f) os2) : SemQ p T (os1 ++ os2) := by
  intro x hx hc
  by_cases hge : 0 ≤ evalRow (p.L - 1) (decRow p f) x
  · obtain ⟨o, ho, hh⟩ := h2 x hx ((cellT_cut p hp T f hf x).2 ⟨hc, hge⟩)
    exact ⟨o, List.mem_append_right _ ho, hh⟩
  · have hlt := not_le.1 hge
    have : 0 ≤ evalRow (p.L - 1) (decRow p nf) x := by rw [hneg]; linarith
    obtain ⟨o, ho, hh⟩ := h1 x hx ((cellT_cut p hp T nf hnf x).2 ⟨hc, this⟩)
    exact ⟨o, List.mem_append_left _ ho, hh⟩

theorem walk_loop_sound2 (H : Hdr) (p : Par) (hp : PF p) (rd : List ℕ → Option (ℕ × ℕ × List ℕ)) (hrd : RdSound H p rd)
    (fuel : ℕ) :
    (∀ ts T ts', ValidT p T → walkQ2 rd p fuel ts T = some ts' →
        ∃ os : List OQ, SemQ p T os ∧ ∀ o ∈ os, OQok H o) ∧
    (∀ FT nfs fs cm T last ts ts', FTok p FT nfs fs → (∃ ts0 wt ts1, readWit H ts0 = some (wt, ts1) ∧ fs = wt.fs H.nv) →
        ValidT p T →
        (∀ j < nfs, cm.testBit j = true → ∀ x, Box x → CellT p T x → 0 ≤ evalRow (p.L - 1) (fs.getD j []) x) →
        (∀ Tb f, last = some (Tb, f) → ValidT p Tb ∧ ValidRow p f ∧ T = cutRow p Tb f) →
        loopQ2 rd p fuel FT nfs T cm last ts = some ts' →
        ∃ os : List OQ, SemQ p T os ∧ ∀ o ∈ os, OQok H o) := by
  induction fuel with
  | zero =>
    refine ⟨?_, ?_⟩
    · intro ts T ts' _ h; simp [walkQ2] at h
    · intro FT nfs fs cm T last ts ts' _ _ _ _ _ h; simp [loopQ2] at h
  | succ fuel ih =>
    obtain ⟨ihw, ihl⟩ := ih
    refine ⟨?_, ?_⟩
    · intro ts T ts' hT h
      cases ts with
      | nil => simp [walkQ2] at h
      | cons t ts =>
        simp only [walkQ2] at h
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
              exact ihl FT nfs _ 0 T none ts1 ts' hft ⟨ts, wt, ts1, hrw, rfl⟩ hT
                (by intro j _ hb; simp at hb) (by intro Tb f hlast; simp at hlast) h
          · rw [if_neg ht1] at h; simp at h
    · intro FT nfs fs cm T last ts ts' hft hfw hT hcm hlast h
      cases ts with
      | nil => simp [loopQ2] at h
      | cons t ts =>
        simp only [loopQ2] at h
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
                have hok2 : rowOKQ p (negRowQ p (facetQ p FT idx)) = true := by simp only [Bool.and_eq_true] at hok; exact hok.2
                obtain ⟨hvn, hevn⟩ := negRow_sem p hp _ hfl hok2
                cases hch : walkQ2 rd p fuel ts1 (cutRow p T (negRowQ p (facetQ p FT idx))) with
                | none => rw [hch] at h; simp at h
                | some ts2 =>
                  rw [hch] at h
                  simp only [] at h
                  obtain ⟨os1, hs1, hok1⟩ := ihw ts1 _ ts2 (validT_cut p hp T _ hT hvn) hch
                  have hT' := validT_cut p hp T _ hT hvr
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
                  obtain ⟨os2, hs2, hok2'⟩ := ihl FT nfs fs _ _ _ ts2 ts' hft hfw hT' hcm' hlast'' h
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
                  have hk : fkQ p T (Nat.mod (facetQ p FT idx) p.XL) F = true := by simp only [Bool.and_eq_true] at hok; exact hok.2
                  have hfact := fkQ_sound p hp T _ F hT hk
                  have hT' := validT_cut p hp T _ hT hvr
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
                  obtain ⟨os2, hs2, hok2'⟩ := ihl FT nfs fs _ _ _ ts1 ts' hft hfw hT' hcm' hlast'' h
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
                      exact ihw ts1 T ts' hT h
                    · rw [if_neg hf2] at h; simp at h
            · rw [if_neg ht3] at h; simp at h

end Delta5.N7acc.Q
