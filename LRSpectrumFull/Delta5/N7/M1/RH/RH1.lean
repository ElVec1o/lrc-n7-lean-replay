import Mathlib
import LRSpectrumFull.Delta5.N7.M1.RH.RH0

/-!
# N7.M1.RH.RH1: soundness of the merged walker (WALK_RH, 2026-12-27, Sonnet 5.5)

`walk_loop_soundRH`: induction of `walk_loop_soundH` (M1/Walk.lean) with the lemma-stack cases of `walk_loop_soundR`
(WLeafRS2): `lemR_ok`, `kok_cut`, `leafRAux_sound`, `fkQ_empty`.
-/

namespace Delta5.N7acc.M1
open Delta5.N7acc Delta5.N7acc.Q

set_option maxHeartbeats 1000000 in
theorem walk_loop_soundRH (H : Hdr) (U : List ℕ) (p : Par) (hp : PF p)
    (rd : List ℕ → Option (ℕ × ℕ × List ℕ)) (hrd : RdSoundW H U p rd) (fuel : ℕ) :
    (∀ ts T K ts' hs, ValidT p T → KOK p T K → walkRH rd p fuel ts T K = some (ts', hs) →
        SemH H U p T hs) ∧
    (∀ FT nfs fs cm T K ts ts' hs, FTok p FT nfs fs → LeafV H U fs → ValidT p T → KOK p T K →
        (∀ j < nfs, cm.testBit j = true → ∀ x, Box x → CellT p T x → 0 ≤ evalRow (p.L - 1) (fs.getD j []) x) →
        loopRH rd p fuel FT nfs T K cm ts = some (ts', hs) → SemH H U p T hs) := by
  induction fuel with
  | zero =>
    refine ⟨?_, ?_⟩
    · intro ts T K ts' hs _ _ h; unfold walkRH at h; simp at h
    · intro FT nfs fs cm T K ts ts' hs _ _ _ _ _ h; unfold loopRH at h; simp at h
  | succ fuel ih =>
    obtain ⟨ihw, ihl⟩ := ih
    refine ⟨?_, ?_⟩
    · -- walkRH
      intro ts T K ts' hs hT hK h
      cases ts with
      | nil => unfold walkRH at h; simp at h
      | cons t ts =>
        unfold walkRH at h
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
              exact ihw ts1 T K' ts' hs hT (lemR_ok p hp T K Hl K' hT hK hl) h
        · rw [if_neg ht6] at h
          by_cases ht4 : t = 4
          · rw [if_pos ht4] at h
            cases ts with
            | nil => simp at h
            | cons id ts1 =>
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨-, rfl⟩ := h
              intro x hx hc
              exact Or.inr ⟨T, by simp, hc⟩
          · rw [if_neg ht4] at h
            by_cases ht1 : t = 1
            · rw [if_pos ht1] at h
              cases hr : rd ts with
              | none => rw [hr] at h; simp at h
              | some r =>
                obtain ⟨FT, nfs, ts1⟩ := r
                rw [hr] at h
                simp only [] at h
                obtain ⟨fs, hlv, hft⟩ := hrd ts FT nfs ts1 hr
                exact ihl FT nfs fs 0 T K ts1 ts' hs hft hlv hT hK
                  (by intro j _ hb; simp at hb) h
            · rw [if_neg ht1] at h; simp at h
    · -- loopRH
      intro FT nfs fs cm T K ts ts' hs hft hfw hT hK hcm h
      cases ts with
      | nil => unfold loopRH at h; simp at h
      | cons t ts =>
        unfold loopRH at h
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
              exact ihl FT nfs fs cm T K' ts1 ts' hs hft hfw hT (lemR_ok p hp T K Hl K' hT hK hl) hcm h
        · rw [if_neg ht6] at h
          by_cases ht2 : t = 2
          · -- tag 2
            rw [if_pos ht2] at h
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
                  cases hch : walkRH rd p fuel ts1 (cutRow p T (negRowQ p (facetQ p FT idx))) K with
                  | none => rw [hch] at h; simp at h
                  | some r1 =>
                    obtain ⟨ts2, hs1⟩ := r1
                    rw [hch] at h
                    simp only [] at h
                    cases hco : loopRH rd p fuel FT nfs (cutRow p T (facetQ p FT idx)) K
                        (Nat.lor cm (Nat.shiftLeft 1 idx)) ts2 with
                    | none => rw [hco] at h; simp at h
                    | some r2 =>
                      obtain ⟨ts3, hs2⟩ := r2
                      rw [hco] at h
                      simp only [Option.some.injEq, Prod.mk.injEq] at h
                      obtain ⟨-, rfl⟩ := h
                      have s1 := ihw ts1 _ K ts2 hs1 (validT_cut p hp T _ hT hvn)
                        (kok_cut p hp T K _ hvn hK) hch
                      have hT' := validT_cut p hp T _ hT hvr
                      have hK' := kok_cut p hp T K _ hvr hK
                      have hcm' := hcm_update p hp fs nfs cm idx T _ hvr hcm (by
                        intro x _ hge
                        rw [hdec] at hge
                        exact hge)
                      have s2 := ihl FT nfs fs _ _ K ts2 ts3 hs2 hft hfw hT' hK' hcm' hco
                      exact semH_split H U p hp T _ _ hvr hvn hevn hs1 hs2 s1 s2
                · rw [if_neg hok] at h; simp at h
              · rw [if_neg hidx] at h; simp at h
          · rw [if_neg ht2] at h
            by_cases ht11 : t = 11
            · -- tag 11: shifted cut 65536 f - e
              rw [if_pos ht11] at h
              match ts, h with
              | idx :: e :: ts1, h =>
                simp only [] at h
                by_cases hidx : Nat.blt idx nfs = true
                · rw [if_pos hidx] at h
                  have hidx' : idx < nfs := Nat.blt_eq ▸ hidx
                  obtain ⟨he, hvr0, hdec, hdecm⟩ := ftok_facet p hp hft idx hidx'
                  by_cases hok : (fitRowB p (shRow p FT idx e) && rowOKQ p (negRowQ p (shF p FT idx e))) = true
                  · rw [if_pos hok] at h
                    have hfit : fitRowB p (shRow p FT idx e) = true := by
                      simp only [Bool.and_eq_true] at hok; exact hok.1
                    have hok2 : rowOKQ p (negRowQ p (shF p FT idx e)) = true := by
                      simp only [Bool.and_eq_true] at hok; exact hok.2
                    have hRF : RowFit p (shRow p FT idx e) := fitRowB_sound p _ hfit
                    have hvr : ValidRow p (shF p FT idx e) := validRow_rowNatQ p hp _ hRF
                    have hdecsh : decRow p (shF p FT idx e) = shRow p FT idx e := decRow_rowNatQ p hp _ hRF
                    have hfl := hvr.2.2
                    obtain ⟨hvn, hevn⟩ := negRow_sem p hp _ hfl hok2
                    cases hch : walkRH rd p fuel ts1 (cutRow p T (negRowQ p (shF p FT idx e))) K with
                    | none => rw [hch] at h; simp at h
                    | some r1 =>
                      obtain ⟨ts2, hs1⟩ := r1
                      rw [hch] at h
                      simp only [] at h
                      cases hco : loopRH rd p fuel FT nfs (cutRow p T (shF p FT idx e)) K
                          (Nat.lor cm (Nat.shiftLeft 1 idx)) ts2 with
                      | none => rw [hco] at h; simp at h
                      | some r2 =>
                        obtain ⟨ts3, hs2⟩ := r2
                        rw [hco] at h
                        simp only [Option.some.injEq, Prod.mk.injEq] at h
                        obtain ⟨-, rfl⟩ := h
                        have s1 := ihw ts1 _ K ts2 hs1 (validT_cut p hp T _ hT hvn)
                          (kok_cut p hp T K _ hvn hK) hch
                        have hT' := validT_cut p hp T _ hT hvr
                        have hK' := kok_cut p hp T K _ hvr hK
                        have hcm' := hcm_update p hp fs nfs cm idx T _ hvr hcm (by
                          intro x _ hge
                          rw [hdecsh] at hge
                          have hsh : shRow p FT idx e = rshift (p.L - 1) (fs.getD idx []) e := by
                            unfold shRow; rw [hdec]
                          rw [hsh, eval_rshift] at hge
                          have he0 : (0 : ℝ) ≤ (e : ℝ) := Nat.cast_nonneg e
                          linarith)
                        have s2 := ihl FT nfs fs _ _ K ts2 ts3 hs2 hft hfw hT' hK' hcm' hco
                        exact semH_split H U p hp T _ _ hvr hvn hevn hs1 hs2 s1 s2
                  · rw [if_neg hok] at h; simp at h
                · rw [if_neg hidx] at h; simp at h
              | [], h => simp at h
              | [_], h => simp at h
            · rw [if_neg ht11] at h
              by_cases ht5 : t = 5
              · -- tag 5
                rw [if_pos ht5] at h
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
                      have hcm' := hcm_update p hp fs nfs cm idx T _ hvr hcm (by
                        intro x _ hge
                        rw [hdec] at hge
                        exact hge)
                      have s2 := ihl FT nfs fs _ _ K ts1 ts' hs hft hfw hT' hK' hcm' h
                      intro x hx hc
                      have hge : 0 ≤ evalRow (p.L - 1) (decRow p (facetQ p FT idx)) x := by
                        have := hfact x hx hc
                        rw [hdec]
                        rw [hdecm] at this
                        exact this
                      exact s2 x hx ((cellT_cut p hp T _ hvr x).2 ⟨hc, hge⟩)
                    · rw [if_neg hok] at h; simp at h
                  · rw [if_neg hidx] at h; simp at h
                | [], h => simp at h
                | [_], h => simp at h
              · rw [if_neg ht5] at h
                by_cases ht3 : t = 3
                · -- tag 3
                  rw [if_pos ht3] at h
                  cases ts with
                  | nil => simp at h
                  | cons flag ts1 =>
                    simp only [] at h
                    by_cases hf0 : flag = 0
                    · rw [if_pos hf0] at h
                      cases hl : leafQ p T FT cm nfs ts1 with
                      | none => rw [hl] at h; simp at h
                      | some ts2 =>
                        rw [hl] at h
                        simp only [Option.some.injEq, Prod.mk.injEq] at h
                        obtain ⟨-, rfl⟩ := h
                        rw [leafQ_eq'] at hl
                        have hl2 := leafAux2_sound p hp FT nfs fs hft T cm hT hcm nfs 0 ts1 _ hl (by omega)
                        intro x hx hc
                        refine Or.inl ⟨fs, hfw, ?_⟩
                        intro f hf
                        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hf
                        have hlen := hft.len
                        have := hl2 x hx hc j (Nat.zero_le _) (by omega)
                        rw [List.getD_eq_getElem _ _ hj] at this
                        exact this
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
                            simp only [Option.some.injEq, Prod.mk.injEq] at h
                            obtain ⟨-, rfl⟩ := h
                            have hl := leafRAux_sound p hp FT nfs fs hft T cm hT K hK hcm nfs 0 _ hlf (by omega)
                            intro x hx hc
                            refine Or.inl ⟨fs, hfw, ?_⟩
                            intro f hf
                            obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hf
                            have hlen := hft.len
                            have := hl x hx hc j (Nat.zero_le _) (by omega)
                            rw [List.getD_eq_getElem _ _ hj] at this
                            exact this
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
                              simp only [Option.some.injEq, Prod.mk.injEq] at h
                              obtain ⟨-, rfl⟩ := h
                              simp only [Bool.and_eq_true, Nat.beq_eq] at hk
                              intro x hx hc
                              exact (fkQ_empty p hp T F hT hk.1 hk.2 x hx hc).elim
                            · rw [if_neg hk] at h; simp at h
                        · rw [if_neg hf5] at h
                          by_cases hf2 : flag = 2
                          · rw [if_pos hf2] at h
                            exact ihw ts1 T K ts' hs hT hK h
                          · rw [if_neg hf2] at h; simp at h
                · rw [if_neg ht3] at h; simp at h

/-- soundness of a chunk for any reader with `RdSoundW` -/
theorem runChunkRH_sound (H : Hdr) (U : List ℕ) (p : Par) (hp : PF p) (rd : List ℕ → Option (ℕ × ℕ × List ℕ))
    (hrd : RdSoundW H U p rd) (fuel : ℕ) (toks : List ℕ) (T0 n0 : ℕ) (hs : List ℕ)
    (h : runChunkRH rd p fuel toks T0 n0 = some hs) : SemH H U p T0 hs := by
  unfold runChunkRH at h
  by_cases htab : tableOKQ p T0 n0 = true
  · rw [if_pos htab] at h
    cases hwk : walkRH rd p fuel toks T0 0 with
    | none => rw [hwk] at h; simp at h
    | some r =>
      obtain ⟨ts', hs'⟩ := r
      rw [hwk] at h
      cases ts' with
      | cons a b => simp at h
      | nil =>
        simp only [Option.some.injEq] at h
        subst h
        exact (walk_loop_soundRH H U p hp rd hrd fuel).1 toks T0 0 [] hs' (tableOK_valid p hp T0 n0 htab)
          (kok_zero p T0) hwk
  · rw [if_neg htab] at h
    simp at h

/-- a checked chunk whose holes are good makes its start cell good -/
theorem chunk_closedRH (H : Hdr) (hH : HdrOK H) (U : List ℕ) (hC : CascOKOn H U) (p : Par) (hp : PF p)
    (hL : p.L = H.nv + 1) (rd : List ℕ → Option (ℕ × ℕ × List ℕ)) (hrd : RdSoundW H U p rd)
    (fuel : ℕ) (toks : List ℕ) (T0 n0 : ℕ) (hs : List ℕ)
    (h : runChunkRH rd p fuel toks T0 n0 = some hs)
    (hch : ∀ T ∈ hs, Good p (GoalW H) T) : Good p (GoalW H) T0 := by
  have hsem := runChunkRH_sound H U p hp rd hrd fuel toks T0 n0 hs h
  intro x hx hc
  rcases hsem x hx hc with ⟨fs, hl, hf⟩ | ⟨T', hT', hc'⟩
  · have hnv : p.L - 1 = H.nv := by omega
    rw [hnv] at hf
    exact leaf_link H hH U hC fs hl x hf
  · exact hch T' hT' x hx hc'

theorem listBeq_eq : ∀ (a b : List ℕ), listBeq a b = true → a = b
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [listBeq] at h
  | _ :: _, [], h => by simp [listBeq] at h
  | a :: as, b :: bs, h => by
    simp only [listBeq, Bool.and_eq_true, Nat.beq_eq] at h
    rw [h.1, listBeq_eq as bs h.2]

theorem runChunkRHB_sound (rd : List ℕ → Option (ℕ × ℕ × List ℕ)) (p : Par) (fuel : ℕ) (toks : List ℕ)
    (T0 n0 : ℕ) (hs : List ℕ) (h : runChunkRHB rd p fuel toks T0 n0 hs = true) :
    runChunkRH rd p fuel toks T0 n0 = some hs := by
  unfold runChunkRHB at h
  cases hr : runChunkRH rd p fuel toks T0 n0 with
  | none => rw [hr] at h; simp at h
  | some hs' =>
    rw [hr] at h
    simp only [] at h
    rw [listBeq_eq _ _ h]

/-- the chunk theorem for the guarded verified hybrid reader: the hypothesis is one closed Bool (`decide +kernel`) -/
theorem chunk_closedRH4 (H : Hdr) (hH : HdrOK H) (U : List ℕ) (hC : CascOKOn H U) (p : Par) (hp : PF p)
    (hL : p.L = H.nv + 1) (fuel : ℕ) (toks : List ℕ) (T0 n0 : ℕ) (hs : List ℕ)
    (h : runChunkRH4 H U p fuel toks T0 n0 hs = true)
    (hch : ∀ T ∈ hs, Good p (GoalW H) T) : Good p (GoalW H) T0 :=
  chunk_closedRH H hH U hC p hp hL _ (rdSoundW_of_V H U p _ (rdSoundV_readWitQ3V H U p hp)) fuel toks T0 n0 hs
    (runChunkRHB_sound _ p fuel toks T0 n0 hs h) hch

/-- hand-off to `st_of_root`: a hole-free root chunk gives `St H.n l` -/
theorem st_of_chunkRH4 (H : Hdr) (hH : HdrOK H) (U : List ℕ) (hC : CascOKOn H U)
    (hnv : H.nv = 2 * (H.n - 1)) (p : Par) (hp : PF p) (hL : p.L = H.nv + 1)
    (fuel : ℕ) (toks : List ℕ) (T0 n0 : ℕ) (hroot : rootOKB H [] p T0 n0 = true)
    (h : runChunkRH4 H U p fuel toks T0 n0 [] = true)
    (l : List (ℕ × ℤ)) (hw : H.wins = winsOf l) : Delta5.K7.St H.n l :=
  st_of_root H hnv p hp hL T0 n0 hroot
    (chunk_closedRH4 H hH U hC p hp hL fuel toks T0 n0 [] h (by intro T hT; simp at hT)) l hw

/-- hand-off to `st7R_of_root` -/
theorem st7R_of_chunkRH4 (H : Hdr) (hH : HdrOK H) (U : List ℕ) (hC : CascOKOn H U) (hn : H.n = 7)
    (hnv : H.nv = 2 * (H.n - 1)) (p : Par) (hp : PF p) (hL : p.L = H.nv + 1)
    (fuel : ℕ) (toks : List ℕ) (T0 n0 : ℕ) (hroot : rootOKB H [row531 H] p T0 n0 = true)
    (h : runChunkRH4 H U p fuel toks T0 n0 [] = true)
    (l : List (ℕ × ℤ)) (hw : H.wins = winsOf l) : Delta5.K7.St7R l :=
  st7R_of_root H hn hnv p hp hL T0 n0 hroot
    (chunk_closedRH4 H hH U hC p hp hL fuel toks T0 n0 [] h (by intro T hT; simp at hT)) l hw

end Delta5.N7acc.M1

#print axioms Delta5.N7acc.M1.walk_loop_soundRH
#print axioms Delta5.N7acc.M1.runChunkRH_sound
#print axioms Delta5.N7acc.M1.chunk_closedRH
#print axioms Delta5.N7acc.M1.chunk_closedRH4
#print axioms Delta5.N7acc.M1.st_of_chunkRH4
#print axioms Delta5.N7acc.M1.st7R_of_chunkRH4
