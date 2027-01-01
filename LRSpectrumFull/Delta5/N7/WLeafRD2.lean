import Mathlib
import LRSpectrumFull.Delta5.N7.WLeafRD1
import LRSpectrumFull.Delta5.N7.M1.RH.RH2

/-!
# N7.M1.RD2: the walker with the dominance leaf (flag 6) and `chunk_closedRD` (DIRECT_LEAF, 2027-01-02)

`walkDm`/`loopDm` are `walkRH`/`loopRH` (RH0) plus the leaf flag 6 (`leafRD`, WLeafRD0); soundness is `walk_loop_soundRH` (RH1) with the
extra case.  The reader must satisfy `RdSoundWD` (facet table FTok plus the extension digits `ExtOK`, WLeafRD1).
`chunk_closedRD` has the SAME hypotheses and conclusion as `chunk_closedRV` (WLeafRV12) and `chunk_closedRH4`.
-/

namespace Delta5.N7acc.M1
open Delta5.N7acc Delta5.N7acc.Q

/-- reader hypothesis of the dominance walker -/
def RdSoundWD (H : Hdr) (U : List ℕ) (p : Par) (rd : List ℕ → Option (ℕ × ℕ × List ℕ)) : Prop :=
  ∀ ts FT nfs ts', rd ts = some (FT, nfs, ts') → ∃ wt, LeafV H U (wt.fs H.nv) ∧ FTok p FT nfs (wt.fs H.nv) ∧ ExtOK p H.nv FT nfs wt

mutual
def walkDm (rd : List ℕ → Option (ℕ × ℕ × List ℕ)) (p : Par) :
    ℕ → List ℕ → ℕ → ℕ → Option (List ℕ × List ℕ)
  | 0, _, _, _ => none
  | _ + 1, [], _, _ => none
  | fuel + 1, t :: ts, T, K =>
    if t = 6 then
      match ts with
      | Hl :: ts' =>
        match lemR p T K Hl with
        | none => none
        | some K' => walkDm rd p fuel ts' T K'
      | [] => none
    else if t = 4 then
      match ts with
      | _ :: ts' => some (ts', [T])
      | [] => none
    else if t = 1 then
      match rd ts with
      | none => none
      | some (FT, nfs, ts') => loopDm rd p fuel FT nfs T K 0 ts'
    else none

def loopDm (rd : List ℕ → Option (ℕ × ℕ × List ℕ)) (p : Par) :
    ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → Option (List ℕ × List ℕ)
  | 0, _, _, _, _, _, _ => none
  | _ + 1, _, _, _, _, _, [] => none
  | fuel + 1, FT, nfs, T, K, cm, t :: ts =>
    if t = 6 then
      match ts with
      | Hl :: ts' =>
        match lemR p T K Hl with
        | none => none
        | some K' => loopDm rd p fuel FT nfs T K' cm ts'
      | [] => none
    else if t = 2 then
      match ts with
      | idx :: ts' =>
        if Nat.blt idx nfs then
          if rowOKQ p (facetQ p FT idx) && rowOKQ p (negRowQ p (facetQ p FT idx)) then
            match walkDm rd p fuel ts' (cutRow p T (negRowQ p (facetQ p FT idx))) K with
            | none => none
            | some (ts'', h1) =>
              match loopDm rd p fuel FT nfs (cutRow p T (facetQ p FT idx)) K
                  (Nat.lor cm (Nat.shiftLeft 1 idx)) ts'' with
              | none => none
              | some (ts3, h2) => some (ts3, h1 ++ h2)
          else none
        else none
      | [] => none
    else if t = 11 then
      match ts with
      | idx :: e :: ts' =>
        if Nat.blt idx nfs then
          if fitRowB p (shRow p FT idx e) && rowOKQ p (negRowQ p (shF p FT idx e)) then
            match walkDm rd p fuel ts' (cutRow p T (negRowQ p (shF p FT idx e))) K with
            | none => none
            | some (ts'', h1) =>
              match loopDm rd p fuel FT nfs (cutRow p T (shF p FT idx e)) K
                  (Nat.lor cm (Nat.shiftLeft 1 idx)) ts'' with
              | none => none
              | some (ts3, h2) => some (ts3, h1 ++ h2)
          else none
        else none
      | _ => none
    else if t = 5 then
      match ts with
      | idx :: F :: ts' =>
        if Nat.blt idx nfs then
          if rowOKQ p (facetQ p FT idx) && fkQ p T (Nat.mod (facetQ p FT idx) p.XL) F then
            loopDm rd p fuel FT nfs (cutRow p T (facetQ p FT idx)) K (Nat.lor cm (Nat.shiftLeft 1 idx)) ts'
          else none
        else none
      | _ => none
    else if t = 3 then
      match ts with
      | flag :: ts' =>
        if flag = 0 then
          match leafQ p T FT cm nfs ts' with
          | none => none
          | some ts'' => some (ts'', [])
        else if flag = 4 then
          match ts' with
          | SL :: ts'' =>
            if leafRAux p K FT cm nfs 0 (Nat.shiftRight SL 32) then some (ts'', []) else none
          | [] => none
        else if flag = 5 then
          match ts' with
          | F :: ts'' => if (Nat.beq (Nat.mod F 4) 2 && fkQ p T 0 F) = true then some (ts'', []) else none
          | [] => none
        else if flag = 6 then
          match ts' with
          | SL :: ts'' =>
            if leafRD p K FT cm nfs (Nat.shiftRight SL 32) then some (ts'', []) else none
          | [] => none
        else if flag = 2 then walkDm rd p fuel ts' T K
        else none
      | [] => none
    else none
end

/-- a chunk: start table check, whole token list consumed, output = the hole cells -/
def runChunkDm (rd : List ℕ → Option (ℕ × ℕ × List ℕ)) (p : Par) (fuel : ℕ) (toks : List ℕ) (T0 n0 : ℕ) :
    Option (List ℕ) :=
  if tableOKQ p T0 n0 = true then
    match walkDm rd p fuel toks T0 0 with
    | some ([], hs) => some hs
    | _ => none
  else none


/-- the Bool wrapper: the chunk checks and its hole list is exactly `hs` -/
def runChunkDmB (rd : List ℕ → Option (ℕ × ℕ × List ℕ)) (p : Par) (fuel : ℕ) (toks : List ℕ) (T0 n0 : ℕ)
    (hs : List ℕ) : Bool :=
  match runChunkDm rd p fuel toks T0 n0 with
  | some hs' => listBeq hs' hs
  | none => false


set_option maxHeartbeats 1000000 in
theorem walk_loop_soundDm (H : Hdr) (U : List ℕ) (p : Par) (hp : PF p) (hL : p.L = H.nv + 1)
    (rd : List ℕ → Option (ℕ × ℕ × List ℕ)) (hrd : RdSoundWD H U p rd) (fuel : ℕ) :
    (∀ ts T K ts' hs, ValidT p T → KOK p T K → walkDm rd p fuel ts T K = some (ts', hs) →
        SemH H U p T hs) ∧
    (∀ FT nfs fs wt cm T K ts ts' hs, fs = wt.fs H.nv → FTok p FT nfs fs → LeafV H U fs → ExtOK p H.nv FT nfs wt → ValidT p T → KOK p T K →
        (∀ j < nfs, cm.testBit j = true → ∀ x, Box x → CellT p T x → 0 ≤ evalRow (p.L - 1) (fs.getD j []) x) →
        loopDm rd p fuel FT nfs T K cm ts = some (ts', hs) → SemH H U p T hs) := by
  induction fuel with
  | zero =>
    refine ⟨?_, ?_⟩
    · intro ts T K ts' hs _ _ h; unfold walkDm at h; simp at h
    · intro FT nfs fs wt cm T K ts ts' hs _ _ _ _ _ _ _ h; unfold loopDm at h; simp at h
  | succ fuel ih =>
    obtain ⟨ihw, ihl⟩ := ih
    refine ⟨?_, ?_⟩
    · -- walkDm
      intro ts T K ts' hs hT hK h
      cases ts with
      | nil => unfold walkDm at h; simp at h
      | cons t ts =>
        unfold walkDm at h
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
                obtain ⟨wt, hlv, hft, hex⟩ := hrd ts FT nfs ts1 hr
                exact ihl FT nfs (wt.fs H.nv) wt 0 T K ts1 ts' hs rfl hft hlv hex hT hK
                  (by intro j _ hb; simp at hb) h
            · rw [if_neg ht1] at h; simp at h
    · -- loopDm
      intro FT nfs fs wt cm T K ts ts' hs hfs hft hfw hex hT hK hcm h
      cases ts with
      | nil => unfold loopDm at h; simp at h
      | cons t ts =>
        unfold loopDm at h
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
              exact ihl FT nfs fs wt cm T K' ts1 ts' hs hfs hft hfw hex hT (lemR_ok p hp T K Hl K' hT hK hl) hcm h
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
                  cases hch : walkDm rd p fuel ts1 (cutRow p T (negRowQ p (facetQ p FT idx))) K with
                  | none => rw [hch] at h; simp at h
                  | some r1 =>
                    obtain ⟨ts2, hs1⟩ := r1
                    rw [hch] at h
                    simp only [] at h
                    cases hco : loopDm rd p fuel FT nfs (cutRow p T (facetQ p FT idx)) K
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
                      have s2 := ihl FT nfs fs wt _ _ K ts2 ts3 hs2 hfs hft hfw hex hT' hK' hcm' hco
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
                    cases hch : walkDm rd p fuel ts1 (cutRow p T (negRowQ p (shF p FT idx e))) K with
                    | none => rw [hch] at h; simp at h
                    | some r1 =>
                      obtain ⟨ts2, hs1⟩ := r1
                      rw [hch] at h
                      simp only [] at h
                      cases hco : loopDm rd p fuel FT nfs (cutRow p T (shF p FT idx e)) K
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
                        have s2 := ihl FT nfs fs wt _ _ K ts2 ts3 hs2 hfs hft hfw hex hT' hK' hcm' hco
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
                      have s2 := ihl FT nfs fs wt _ _ K ts1 ts' hs hfs hft hfw hex hT' hK' hcm' h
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
                          by_cases hf6 : flag = 6
                          · -- the dominance leaf
                            rw [if_pos hf6] at h
                            cases ts1 with
                            | nil => simp at h
                            | cons SL ts2 =>
                              simp only [] at h
                              by_cases hlf : leafRD p K FT cm nfs (Nat.shiftRight SL 32) = true
                              · rw [if_pos hlf] at h
                                simp only [Option.some.injEq, Prod.mk.injEq] at h
                                obtain ⟨-, rfl⟩ := h
                                subst hfs
                                intro x hx hc
                                exact Or.inl ⟨wt.fs H.nv, hfw, fun f hf =>
                                  leafRD_sound p hp H.nv hL FT nfs wt hft hex T cm hT K hK hcm _ hlf x hx hc f hf⟩
                              · rw [if_neg hlf] at h; simp at h
                          · rw [if_neg hf6] at h
                            by_cases hf2 : flag = 2
                            · rw [if_pos hf2] at h
                              exact ihw ts1 T K ts' hs hT hK h
                            · rw [if_neg hf2] at h; simp at h
                · rw [if_neg ht3] at h; simp at h


/-- soundness of a chunk for any reader with `RdSoundWD` -/
theorem runChunkDm_sound (H : Hdr) (U : List ℕ) (p : Par) (hp : PF p) (hL : p.L = H.nv + 1) (rd : List ℕ → Option (ℕ × ℕ × List ℕ))
    (hrd : RdSoundWD H U p rd) (fuel : ℕ) (toks : List ℕ) (T0 n0 : ℕ) (hs : List ℕ)
    (h : runChunkDm rd p fuel toks T0 n0 = some hs) : SemH H U p T0 hs := by
  unfold runChunkDm at h
  by_cases htab : tableOKQ p T0 n0 = true
  · rw [if_pos htab] at h
    cases hwk : walkDm rd p fuel toks T0 0 with
    | none => rw [hwk] at h; simp at h
    | some r =>
      obtain ⟨ts', hs'⟩ := r
      rw [hwk] at h
      cases ts' with
      | cons a b => simp at h
      | nil =>
        simp only [Option.some.injEq] at h
        subst h
        exact (walk_loop_soundDm H U p hp hL rd hrd fuel).1 toks T0 0 [] hs' (tableOK_valid p hp T0 n0 htab)
          (kok_zero p T0) hwk
  · rw [if_neg htab] at h
    simp at h


/-- a checked chunk whose holes are good makes its start cell good -/
theorem chunk_closedDm (H : Hdr) (hH : HdrOK H) (U : List ℕ) (hC : CascOKOn H U) (p : Par) (hp : PF p)
    (hL : p.L = H.nv + 1) (rd : List ℕ → Option (ℕ × ℕ × List ℕ)) (hrd : RdSoundWD H U p rd)
    (fuel : ℕ) (toks : List ℕ) (T0 n0 : ℕ) (hs : List ℕ)
    (h : runChunkDm rd p fuel toks T0 n0 = some hs)
    (hch : ∀ T ∈ hs, Good p (GoalW H) T) : Good p (GoalW H) T0 := by
  have hsem := runChunkDm_sound H U p hp hL rd hrd fuel toks T0 n0 hs h
  intro x hx hc
  rcases hsem x hx hc with ⟨fs, hl, hf⟩ | ⟨T', hT', hc'⟩
  · have hnv : p.L - 1 = H.nv := by omega
    rw [hnv] at hf
    exact leaf_link H hH U hC fs hl x hf
  · exact hch T' hT' x hx hc'


theorem runChunkDmB_sound (rd : List ℕ → Option (ℕ × ℕ × List ℕ)) (p : Par) (fuel : ℕ) (toks : List ℕ)
    (T0 n0 : ℕ) (hs : List ℕ) (h : runChunkDmB rd p fuel toks T0 n0 hs = true) :
    runChunkDm rd p fuel toks T0 n0 = some hs := by
  unfold runChunkDmB at h
  cases hr : runChunkDm rd p fuel toks T0 n0 with
  | none => rw [hr] at h; simp at h
  | some hs' =>
    rw [hr] at h
    simp only [] at h
    rw [listBeq_eq _ _ h]



/-- the extended packed reader behind the walker guard -/
def readWitRDV (H : Hdr) (U : List ℕ) (p : Par) (ts : List ℕ) : Option (ℕ × ℕ × List ℕ) :=
  if wguard H U ts = true then readWitRD H p ts else none

theorem rdSoundWD_readWitRDV (H : Hdr) (U : List ℕ) (p : Par) (hp : PF p) (hH : hdrOKV H p = true) :
    RdSoundWD H U p (readWitRDV H U p) := by
  intro ts FT nfs ts' h
  unfold readWitRDV at h
  by_cases hg : wguard H U ts = true
  · rw [if_pos hg] at h
    obtain ⟨wt, hr, hft, hex⟩ := rdSound_readWitRD H p hp hH ts FT nfs ts' h
    refine ⟨wt, ⟨ts, wt, ts', ?_, rfl⟩, hft, hex⟩
    unfold readWitV
    rw [if_pos hg]
    exact hr
  · rw [if_neg hg] at h
    simp at h

/-- the executable checker: header facts once, then the chunk walk with the extended packed reader and the dominance leaf -/
def runChunkRD (H : Hdr) (U : List ℕ) (p : Par) (fuel : ℕ) (toks : List ℕ) (T0 n0 : ℕ) (hs : List ℕ) : Bool :=
  hdrOKV H p && runChunkDmB (readWitRDV H U p) p fuel toks T0 n0 hs

/-- the chunk theorem: same conclusion and hypotheses as `chunk_closedRV` -/
theorem chunk_closedRD (H : Hdr) (hH : HdrOK H) (U : List ℕ) (hC : CascOKOn H U) (p : Par) (hp : PF p)
    (hL : p.L = H.nv + 1) (fuel : ℕ) (toks : List ℕ) (T0 n0 : ℕ) (hs : List ℕ)
    (h : runChunkRD H U p fuel toks T0 n0 hs = true)
    (hch : ∀ T ∈ hs, Good p (GoalW H) T) : Good p (GoalW H) T0 := by
  unfold runChunkRD at h
  simp only [Bool.and_eq_true] at h
  exact chunk_closedDm H hH U hC p hp hL _ (rdSoundWD_readWitRDV H U p hp h.1) fuel toks T0 n0 hs
    (runChunkDmB_sound _ p fuel toks T0 n0 hs h.2) hch

end Delta5.N7acc.M1

#print axioms Delta5.N7acc.M1.walk_loop_soundDm
#print axioms Delta5.N7acc.M1.rdSoundWD_readWitRDV
#print axioms Delta5.N7acc.M1.chunk_closedRD
