import Mathlib
import LRSpectrumFull.Delta5.N7.M1.M1A

/-!
# N7.M1.Walk: the walker copy that returns the hole cells (M2, LEAN_M1, 2026-12-27, Sonnet 5.5)

NOT COMPILED.  Copy of `walkQ2`/`loopQ2` (WLeafQ2L) with these changes:
* returns the list of HOLE cells `T` it met (tag 4), together with the remaining tokens;
* flag 1 (degenerate close) is rejected (`none`): the three certificates have none (spot test, OPUS_M1);
* tag 11 (shifted cut `h = 65536 f - e`) is supported.  It is rare (1 in L26, 7 in F12356), so it is done with LIST arithmetic
  (decode the facet row, `rshift`, re-pack with `rowNatQ`, runtime check `fitRowB`), no packed Nat lemma needed;
* the leaf predicate is `LeafV H U` (guarded reader), not `OQok`.

Soundness: `runChunkH_sound`: a chunk that checks and returns holes `hs` gives, for every box point of the start cell,
either a leaf (`LeafV`, all its facets `>= 0` at the point) or membership in the cell of a hole `T' in hs`.
-/

namespace Delta5.N7acc.M1
open Delta5.N7acc Delta5.N7acc.Q

/-- decoded shifted facet row `65536 f_idx - e` (list arithmetic; only used for tag 11) -/
def shRow (p : Par) (FT idx e : ℕ) : List ℤ := rshift (p.L - 1) (decRow p (facetQ p FT idx)) e

/-- its packed form -/
def shF (p : Par) (FT idx e : ℕ) : ℕ := rowNatQ p (shRow p FT idx e)

mutual
def walkH (rd : List ℕ → Option (ℕ × ℕ × List ℕ)) (p : Par) : ℕ → List ℕ → ℕ → Option (List ℕ × List ℕ)
  | 0, _, _ => none
  | _ + 1, [], _ => none
  | fuel + 1, t :: ts, T =>
    if t = 4 then
      match ts with
      | _ :: ts' => some (ts', [T])
      | [] => none
    else if t = 1 then
      match rd ts with
      | none => none
      | some (FT, nfs, ts') => loopH rd p fuel FT nfs T 0 ts'
    else none

def loopH (rd : List ℕ → Option (ℕ × ℕ × List ℕ)) (p : Par) : ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → Option (List ℕ × List ℕ)
  | 0, _, _, _, _, _ => none
  | _ + 1, _, _, _, _, [] => none
  | fuel + 1, FT, nfs, T, cm, t :: ts =>
    if t = 2 then
      match ts with
      | idx :: ts' =>
        if Nat.blt idx nfs then
          if rowOKQ p (facetQ p FT idx) && rowOKQ p (negRowQ p (facetQ p FT idx)) then
            match walkH rd p fuel ts' (cutRow p T (negRowQ p (facetQ p FT idx))) with
            | none => none
            | some (ts'', h1) =>
              match loopH rd p fuel FT nfs (cutRow p T (facetQ p FT idx)) (Nat.lor cm (Nat.shiftLeft 1 idx)) ts'' with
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
            match walkH rd p fuel ts' (cutRow p T (negRowQ p (shF p FT idx e))) with
            | none => none
            | some (ts'', h1) =>
              match loopH rd p fuel FT nfs (cutRow p T (shF p FT idx e)) (Nat.lor cm (Nat.shiftLeft 1 idx)) ts'' with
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
            loopH rd p fuel FT nfs (cutRow p T (facetQ p FT idx)) (Nat.lor cm (Nat.shiftLeft 1 idx)) ts'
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
        else if flag = 2 then walkH rd p fuel ts' T
        else none
      | [] => none
    else none
end

/-- a chunk: the start table must be a table, the token list must be consumed; the output is the list of hole cells -/
def runChunkH (rd : List ℕ → Option (ℕ × ℕ × List ℕ)) (p : Par) (fuel : ℕ) (toks : List ℕ) (T0 n0 : ℕ) :
    Option (List ℕ) :=
  if tableOKQ p T0 n0 = true then
    match walkH rd p fuel toks T0 with
    | some ([], hs) => some hs
    | _ => none
  else none

/-! ## soundness -/

/-- every box point of the cell `T` is in the region of a guarded leaf or in the cell of a hole of `hs` -/
def SemH (H : Hdr) (U : List ℕ) (p : Par) (T : ℕ) (hs : List ℕ) : Prop :=
  ∀ x : ℕ → ℝ, Box x → CellT p T x →
    (∃ fs, LeafV H U fs ∧ ∀ f ∈ fs, 0 ≤ evalRow (p.L - 1) f x) ∨ ∃ T' ∈ hs, CellT p T' x

lemma semH_split (H : Hdr) (U : List ℕ) (p : Par) (hp : PF p) (T f nf : ℕ) (hf : ValidRow p f) (hnf : ValidRow p nf)
    (hneg : ∀ x, evalRow (p.L - 1) (decRow p nf) x = - evalRow (p.L - 1) (decRow p f) x)
    (hs1 hs2 : List ℕ) (h1 : SemH H U p (cutRow p T nf) hs1) (h2 : SemH H U p (cutRow p T f) hs2) :
    SemH H U p T (hs1 ++ hs2) := by
  intro x hx hc
  by_cases hge : 0 ≤ evalRow (p.L - 1) (decRow p f) x
  · rcases h2 x hx ((cellT_cut p hp T f hf x).2 ⟨hc, hge⟩) with hl | ⟨T', hT', hh⟩
    · exact Or.inl hl
    · exact Or.inr ⟨T', List.mem_append_right _ hT', hh⟩
  · have hlt := not_le.1 hge
    have : 0 ≤ evalRow (p.L - 1) (decRow p nf) x := by rw [hneg]; linarith
    rcases h1 x hx ((cellT_cut p hp T nf hnf x).2 ⟨hc, this⟩) with hl | ⟨T', hT', hh⟩
    · exact Or.inl hl
    · exact Or.inr ⟨T', List.mem_append_left _ hT', hh⟩

/-- the cut-mask invariant after cutting on a row `f` whose nonnegativity implies that of facet `idx` -/
lemma hcm_update (p : Par) (hp : PF p) (fs : List (List ℤ)) (nfs cm idx T f : ℕ) (hvf : ValidRow p f)
    (hcm : ∀ j < nfs, cm.testBit j = true → ∀ x, Box x → CellT p T x → 0 ≤ evalRow (p.L - 1) (fs.getD j []) x)
    (hfac : ∀ x, Box x → 0 ≤ evalRow (p.L - 1) (decRow p f) x → 0 ≤ evalRow (p.L - 1) (fs.getD idx []) x) :
    ∀ j < nfs, (Nat.lor cm (Nat.shiftLeft 1 idx)).testBit j = true → ∀ x, Box x →
      CellT p (cutRow p T f) x → 0 ≤ evalRow (p.L - 1) (fs.getD j []) x := by
  intro j hj hb x hx hcell
  rw [testBit_cm_update] at hb
  have hcl := (cellT_cut p hp T f hvf x).1 hcell
  rcases hb with hb | rfl
  · exact hcm j hj hb x hx hcl.1
  · exact hfac x hx hcl.2

theorem walk_loop_soundH (H : Hdr) (U : List ℕ) (p : Par) (hp : PF p) (rd : List ℕ → Option (ℕ × ℕ × List ℕ))
    (hrd : RdSoundV H U p rd) (fuel : ℕ) :
    (∀ ts T ts' hs, ValidT p T → walkH rd p fuel ts T = some (ts', hs) → SemH H U p T hs) ∧
    (∀ FT nfs fs cm T ts ts' hs, FTok p FT nfs fs →
        (∃ ts0 wt ts1, readWitV H U ts0 = some (wt, ts1) ∧ fs = wt.fs H.nv) → ValidT p T →
        (∀ j < nfs, cm.testBit j = true → ∀ x, Box x → CellT p T x → 0 ≤ evalRow (p.L - 1) (fs.getD j []) x) →
        loopH rd p fuel FT nfs T cm ts = some (ts', hs) → SemH H U p T hs) := by
  induction fuel with
  | zero =>
    refine ⟨?_, ?_⟩
    · intro ts T ts' hs _ h; simp [walkH] at h
    · intro FT nfs fs cm T ts ts' hs _ _ _ _ h; simp [loopH] at h
  | succ fuel ih =>
    obtain ⟨ihw, ihl⟩ := ih
    refine ⟨?_, ?_⟩
    · -- walkH
      intro ts T ts' hs hT h
      cases ts with
      | nil => simp [walkH] at h
      | cons t ts =>
        simp only [walkH] at h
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
              obtain ⟨wt, hrw, hft⟩ := hrd ts FT nfs ts1 hr
              exact ihl FT nfs _ 0 T ts1 ts' hs hft ⟨ts, wt, ts1, hrw, rfl⟩ hT
                (by intro j _ hb; simp at hb) h
          · rw [if_neg ht1] at h; simp at h
    · -- loopH
      intro FT nfs fs cm T ts ts' hs hft hfw hT hcm h
      cases ts with
      | nil => simp [loopH] at h
      | cons t ts =>
        simp only [loopH] at h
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
                cases hch : walkH rd p fuel ts1 (cutRow p T (negRowQ p (facetQ p FT idx))) with
                | none => rw [hch] at h; simp at h
                | some r1 =>
                  obtain ⟨ts2, hs1⟩ := r1
                  rw [hch] at h
                  simp only [] at h
                  cases hco : loopH rd p fuel FT nfs (cutRow p T (facetQ p FT idx))
                      (Nat.lor cm (Nat.shiftLeft 1 idx)) ts2 with
                  | none => rw [hco] at h; simp at h
                  | some r2 =>
                    obtain ⟨ts3, hs2⟩ := r2
                    rw [hco] at h
                    simp only [Option.some.injEq, Prod.mk.injEq] at h
                    obtain ⟨-, rfl⟩ := h
                    have s1 := ihw ts1 _ ts2 hs1 (validT_cut p hp T _ hT hvn) hch
                    have hT' := validT_cut p hp T _ hT hvr
                    have hcm' := hcm_update p hp fs nfs cm idx T _ hvr hcm (by
                      intro x _ hge
                      rw [hdec] at hge
                      exact hge)
                    have s2 := ihl FT nfs fs _ _ ts2 ts3 hs2 hft hfw hT' hcm' hco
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
                  cases hch : walkH rd p fuel ts1 (cutRow p T (negRowQ p (shF p FT idx e))) with
                  | none => rw [hch] at h; simp at h
                  | some r1 =>
                    obtain ⟨ts2, hs1⟩ := r1
                    rw [hch] at h
                    simp only [] at h
                    cases hco : loopH rd p fuel FT nfs (cutRow p T (shF p FT idx e))
                        (Nat.lor cm (Nat.shiftLeft 1 idx)) ts2 with
                    | none => rw [hco] at h; simp at h
                    | some r2 =>
                      obtain ⟨ts3, hs2⟩ := r2
                      rw [hco] at h
                      simp only [Option.some.injEq, Prod.mk.injEq] at h
                      obtain ⟨-, rfl⟩ := h
                      have s1 := ihw ts1 _ ts2 hs1 (validT_cut p hp T _ hT hvn) hch
                      have hT' := validT_cut p hp T _ hT hvr
                      have hcm' := hcm_update p hp fs nfs cm idx T _ hvr hcm (by
                        intro x _ hge
                        rw [hdecsh] at hge
                        have hsh : shRow p FT idx e = rshift (p.L - 1) (fs.getD idx []) e := by
                          unfold shRow; rw [hdec]
                        rw [hsh, eval_rshift] at hge
                        have he0 : (0 : ℝ) ≤ (e : ℝ) := Nat.cast_nonneg e
                        linarith)
                      have s2 := ihl FT nfs fs _ _ ts2 ts3 hs2 hft hfw hT' hcm' hco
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
                    have hcm' := hcm_update p hp fs nfs cm idx T _ hvr hcm (by
                      intro x _ hge
                      rw [hdec] at hge
                      exact hge)
                    have s2 := ihl FT nfs fs _ _ ts1 ts' hs hft hfw hT' hcm' h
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
                    by_cases hf2 : flag = 2
                    · rw [if_pos hf2] at h
                      exact ihw ts1 T ts' hs hT h
                    · rw [if_neg hf2] at h; simp at h
              · rw [if_neg ht3] at h; simp at h

/-- soundness of a chunk -/
theorem runChunkH_sound (H : Hdr) (U : List ℕ) (p : Par) (hp : PF p) (rd : List ℕ → Option (ℕ × ℕ × List ℕ))
    (hrd : RdSoundV H U p rd) (fuel : ℕ) (toks : List ℕ) (T0 n0 : ℕ) (hs : List ℕ)
    (h : runChunkH rd p fuel toks T0 n0 = some hs) : SemH H U p T0 hs := by
  unfold runChunkH at h
  by_cases htab : tableOKQ p T0 n0 = true
  · rw [if_pos htab] at h
    cases hwk : walkH rd p fuel toks T0 with
    | none => rw [hwk] at h; simp at h
    | some r =>
      obtain ⟨ts', hs'⟩ := r
      rw [hwk] at h
      cases ts' with
      | cons a b => simp at h
      | nil =>
        simp only [Option.some.injEq] at h
        subst h
        exact (walk_loop_soundH H U p hp rd hrd fuel).1 toks T0 [] hs' (tableOK_valid p hp T0 n0 htab) hwk
  · rw [if_neg htab] at h
    simp at h

end Delta5.N7acc.M1
