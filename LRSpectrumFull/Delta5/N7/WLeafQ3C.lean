import Mathlib
import LRSpectrumFull.Delta5.N7.WLeafQ3B

/-!
# N7.WLeafQ3C: the fast hybrid reader `readWitQ3` and `RdSound` (LEAN_WLEAFQ3, 2026-12-26)

Value facets and the semantic pieces (`lows`, `ups`, `jf`) come from the verified reader `readWit` (rows as `List ℤ`); the
`(k+1)^2` pair facets `up - low - jf` are built on the packed rows with Nat arithmetic and runtime lane checks (`pairOK`),
soundness by `pair_pack`.  Final: `runChunkQ4_sound`.
-/

namespace Delta5.N7acc.Q
open Delta5.N7acc

def addVals (p : Par) : List (List ℤ) → ℕ × ℕ → Option (ℕ × ℕ)
  | [], st => some st
  | r :: rs, st => if fitRowB p r then addVals p rs (addRow p st (rowNatQ p r)) else none

lemma addVals_sound (p : Par) (hp : PF p) : ∀ (rs : List (List ℤ)) (st st' : ℕ × ℕ) (xs : List ℕ),
    addVals p rs st = some st' → TabInv p st.1 st.2 xs →
      TabInv p st'.1 st'.2 (xs ++ rs.map (rowNatQ p)) ∧ ∀ r ∈ rs, RowFit p r := by
  intro rs
  induction rs with
  | nil =>
    intro st st' xs h hT
    simp only [addVals, Option.some.injEq] at h; subst h
    exact ⟨by simpa using hT, fun r hr => absurd hr (by simp)⟩
  | cons r rs ih =>
    intro st st' xs h hT
    simp only [addVals] at h
    by_cases hf : fitRowB p r = true
    · rw [if_pos hf] at h
      have hr := fitRowB_sound p r hf
      have hx := (validRow_rowNatQ p hp r hr).1
      have hT' := tabInv_add p hp st.1 st.2 xs hT _ hx
      obtain ⟨h1, h2⟩ := ih _ st' _ h hT'
      refine ⟨by simpa using h1, ?_⟩
      intro r' hr'
      rcases List.mem_cons.1 hr' with rfl | hr'
      · exact hr
      · exact h2 r' hr'
    · rw [if_neg hf] at h; simp at h

def pairIn (p : Par) (jz : Bool) (lowsN upsN : List ℕ) (jfN ia : ℕ) : ℕ → ℕ × ℕ → Option (ℕ × ℕ)
  | 0, st => some st
  | m + 1, st =>
    match pairIn p jz lowsN upsN jfN ia m st with
    | none => none
    | some st' =>
      if (jz && Nat.beq ia m) = true then some st'
      else if pairOK p (lowsN.getD ia 0) (upsN.getD m 0) jfN = true then
        some (addRow p st' (Nat.add (pairR p (lowsN.getD ia 0) (upsN.getD m 0) jfN) p.XL))
      else none

def pairOut (p : Par) (jz : Bool) (lowsN upsN : List ℕ) (jfN nb : ℕ) : ℕ → ℕ × ℕ → Option (ℕ × ℕ)
  | 0, st => some st
  | n + 1, st =>
    match pairOut p jz lowsN upsN jfN nb n st with
    | none => none
    | some st' => pairIn p jz lowsN upsN jfN n nb st'

def rowsIn (nv : ℕ) (lows ups : List Row) (jf : Row) (jz : Bool) (ia m : ℕ) : List Row :=
  (List.range m).filterMap fun ib =>
    if ia = ib ∧ jz = true then none else some (pr nv (lows.getD ia []) (ups.getD ib []) jf)

def rowsOut (nv : ℕ) (lows ups : List Row) (jf : Row) (jz : Bool) (n nb : ℕ) : List Row :=
  (List.range n).flatMap fun ia => rowsIn nv lows ups jf jz ia nb

lemma pairsOf_eq (nv : ℕ) (w : Wit) :
    pairsOf nv w = rowsOut nv w.lows w.ups w.jf w.jz w.lows.length w.ups.length := rfl

lemma getD_map_pack (p : Par) (l : List (List ℤ)) (i : ℕ) (hi : i < l.length) :
    (l.map (packQ p)).getD i 0 = packQ p (l.getD i []) := by
  rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getD_eq_getElem _ _ hi]; simp

lemma pairIn_sound (p : Par) (hp : PF p) (nv : ℕ) (hL : p.L = nv + 1) (lows ups : List Row) (jf : Row) (jz : Bool) (ia : ℕ)
    (hia : ia < lows.length) (hlf : ∀ r ∈ lows, RowFit p r) (huf : ∀ r ∈ ups, RowFit p r) (hjf : RowFit p jf) :
    ∀ m, m ≤ ups.length → ∀ (st st' : ℕ × ℕ) (xs : List ℕ),
      pairIn p jz (lows.map (packQ p)) (ups.map (packQ p)) (packQ p jf) ia m st = some st' →
      TabInv p st.1 st.2 xs →
      TabInv p st'.1 st'.2 (xs ++ (rowsIn nv lows ups jf jz ia m).map (rowNatQ p)) ∧
        ∀ r ∈ rowsIn nv lows ups jf jz ia m, RowFit p r := by
  intro m
  induction m with
  | zero =>
    intro _ st st' xs h hT
    simp only [pairIn, Option.some.injEq] at h; subst h
    simpa [rowsIn] using hT
  | succ m ih =>
    intro hm st st' xs h hT
    simp only [pairIn] at h
    cases hin : pairIn p jz (lows.map (packQ p)) (ups.map (packQ p)) (packQ p jf) ia m st with
    | none => rw [hin] at h; simp at h
    | some st1 =>
      rw [hin] at h
      simp only [] at h
      obtain ⟨hT1, hF1⟩ := ih (by omega) st st1 xs hin hT
      have hrows : rowsIn nv lows ups jf jz ia (m + 1) = rowsIn nv lows ups jf jz ia m ++
          (if ia = m ∧ jz = true then [] else [pr nv (lows.getD ia []) (ups.getD m []) jf]) := by
        unfold rowsIn
        rw [List.range_succ, List.filterMap_append]
        by_cases hc : ia = m ∧ jz = true <;> simp [hc]
      rw [hrows]
      by_cases hsk : (jz && Nat.beq ia m) = true
      · rw [if_pos hsk] at h
        simp only [Option.some.injEq] at h; subst h
        have hc : ia = m ∧ jz = true := by simpa [Bool.and_eq_true, Nat.beq_eq, and_comm] using hsk
        rw [if_pos hc]
        simpa using ⟨hT1, hF1⟩
      · rw [if_neg hsk] at h
        have hc : ¬ (ia = m ∧ jz = true) := by
          intro hc'; apply hsk; simp [hc'.2, Nat.beq_eq, hc'.1]
        rw [if_neg hc]
        by_cases hok : pairOK p ((lows.map (packQ p)).getD ia 0) ((ups.map (packQ p)).getD m 0) (packQ p jf) = true
        · rw [if_pos hok] at h
          simp only [Option.some.injEq] at h; subst h
          have hmu : m < ups.length := by omega
          rw [getD_map_pack p lows ia hia, getD_map_pack p ups m hmu] at hok
          have hla : lows.getD ia [] ∈ lows := by
            rw [List.getD_eq_getElem _ _ hia]; exact List.getElem_mem hia
          have hub : ups.getD m [] ∈ ups := by
            rw [List.getD_eq_getElem _ _ hmu]; exact List.getElem_mem hmu
          obtain ⟨hfit, hEq⟩ := pair_pack p hp nv hL _ _ _ (hlf _ hla) (huf _ hub) hjf hok
          have hx : Nat.add (pairR p (packQ p (lows.getD ia [])) (packQ p (ups.getD m [])) (packQ p jf)) p.XL
              = rowNatQ p (pr nv (lows.getD ia []) (ups.getD m []) jf) := by
            rw [hEq]; rfl
          have hlt := (validRow_rowNatQ p hp _ hfit).1
          rw [getD_map_pack p lows ia hia, getD_map_pack p ups m hmu, hx]
          have hT2 := tabInv_add p hp st1.1 st1.2 _ hT1 _ hlt
          refine ⟨?_, ?_⟩
          · have : TabInv p (addRow p st1 (rowNatQ p (pr nv (lows.getD ia []) (ups.getD m []) jf))).1
                (addRow p st1 (rowNatQ p (pr nv (lows.getD ia []) (ups.getD m []) jf))).2
                ((xs ++ (rowsIn nv lows ups jf jz ia m).map (rowNatQ p)) ++ [rowNatQ p (pr nv (lows.getD ia []) (ups.getD m []) jf)]) := hT2
            simpa only [List.map_append, List.map_cons, List.map_nil, List.append_assoc] using this
          · intro r hr
            rcases List.mem_append.1 hr with hr | hr
            · exact hF1 r hr
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rw [hr]; exact hfit
        · rw [if_neg hok] at h; simp at h

lemma pairOut_sound (p : Par) (hp : PF p) (nv : ℕ) (hL : p.L = nv + 1) (lows ups : List Row) (jf : Row) (jz : Bool)
    (hlf : ∀ r ∈ lows, RowFit p r) (huf : ∀ r ∈ ups, RowFit p r) (hjf : RowFit p jf) :
    ∀ n, n ≤ lows.length → ∀ (st st' : ℕ × ℕ) (xs : List ℕ),
      pairOut p jz (lows.map (packQ p)) (ups.map (packQ p)) (packQ p jf) ups.length n st = some st' →
      TabInv p st.1 st.2 xs →
      TabInv p st'.1 st'.2 (xs ++ (rowsOut nv lows ups jf jz n ups.length).map (rowNatQ p)) ∧
        ∀ r ∈ rowsOut nv lows ups jf jz n ups.length, RowFit p r := by
  intro n
  induction n with
  | zero =>
    intro _ st st' xs h hT
    simp only [pairOut, Option.some.injEq] at h; subst h
    simpa [rowsOut] using hT
  | succ n ih =>
    intro hn st st' xs h hT
    simp only [pairOut] at h
    cases hin : pairOut p jz (lows.map (packQ p)) (ups.map (packQ p)) (packQ p jf) ups.length n st with
    | none => rw [hin] at h; simp at h
    | some st1 =>
      rw [hin] at h
      simp only [] at h
      obtain ⟨hT1, hF1⟩ := ih (by omega) st st1 xs hin hT
      obtain ⟨hT2, hF2⟩ := pairIn_sound p hp nv hL lows ups jf jz n (by omega) hlf huf hjf ups.length le_rfl st1 st' _ h hT1
      have hrows : rowsOut nv lows ups jf jz (n + 1) ups.length =
          rowsOut nv lows ups jf jz n ups.length ++ rowsIn nv lows ups jf jz n ups.length := by
        unfold rowsOut
        rw [List.range_succ, List.flatMap_append]
        simp
      rw [hrows]
      refine ⟨by simpa [List.append_assoc] using hT2, ?_⟩
      intro r hr
      rcases List.mem_append.1 hr with hr | hr
      · exact hF1 r hr
      · exact hF2 r hr

/-- the fast hybrid witness reader -/
def readWitQ3 (H : Hdr) (p : Par) (ts : List ℕ) : Option (ℕ × ℕ × List ℕ) :=
  match readWit H ts with
  | none => none
  | some (wt, ts') =>
    if Nat.beq p.L (H.nv + 1) = true then
      match addVals p wt.val (0, 0) with
      | none => none
      | some st1 =>
        if (wt.lows.isEmpty || (wt.lows.all (fitRowB p) && wt.ups.all (fitRowB p) && fitRowB p wt.jf)) = true then
          match pairOut p wt.jz (wt.lows.map (packQ p)) (wt.ups.map (packQ p)) (packQ p wt.jf) wt.ups.length
              wt.lows.length st1 with
          | none => none
          | some st2 => some (st2.1, st2.2, ts')
        else none
    else none

theorem rdSound_readWitQ3 (H : Hdr) (p : Par) (hp : PF p) : RdSound H p (readWitQ3 H p) := by
  intro ts FT nfs ts' h
  unfold readWitQ3 at h
  cases hr : readWit H ts with
  | none => rw [hr] at h; simp at h
  | some r =>
    obtain ⟨wt, ts1⟩ := r
    rw [hr] at h
    simp only [] at h
    by_cases hL : Nat.beq p.L (H.nv + 1) = true
    · rw [if_pos hL] at h
      have hL' : p.L = H.nv + 1 := by simpa [Nat.beq_eq] using hL
      cases hv : addVals p wt.val (0, 0) with
      | none => rw [hv] at h; simp at h
      | some st1 =>
        rw [hv] at h
        simp only [] at h
        obtain ⟨hT1, hF1⟩ := addVals_sound p hp wt.val (0, 0) st1 [] hv (tabInv_nil p)
        by_cases hc : (wt.lows.isEmpty || (wt.lows.all (fitRowB p) && wt.ups.all (fitRowB p) && fitRowB p wt.jf)) = true
        · rw [if_pos hc] at h
          cases hpo : pairOut p wt.jz (wt.lows.map (packQ p)) (wt.ups.map (packQ p)) (packQ p wt.jf) wt.ups.length
              wt.lows.length st1 with
          | none => rw [hpo] at h; simp at h
          | some st2 =>
            rw [hpo] at h
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl⟩ := h
            -- semantic pieces
            have hpair : TabInv p st2.1 st2.2 ([] ++ wt.val.map (rowNatQ p) ++ (pairsOf H.nv wt).map (rowNatQ p)) ∧
                ∀ r ∈ pairsOf H.nv wt, RowFit p r := by
              by_cases hne : wt.lows.isEmpty = true
              · have hl0 : wt.lows = [] := List.isEmpty_iff.1 hne
                rw [hl0] at hpo
                simp only [List.length_nil, pairOut, Option.some.injEq] at hpo
                subst hpo
                have : pairsOf H.nv wt = [] := by rw [pairsOf_eq, hl0]; simp [rowsOut]
                rw [this]
                exact ⟨by simpa using hT1, fun r hr => absurd hr (by simp)⟩
              · have hall : (wt.lows.all (fitRowB p) && wt.ups.all (fitRowB p) && fitRowB p wt.jf) = true := by
                  simpa [hne] using hc
                simp only [Bool.and_eq_true, List.all_eq_true] at hall
                obtain ⟨⟨hla, hua⟩, hja⟩ := hall
                have := pairOut_sound p hp H.nv hL' wt.lows wt.ups wt.jf wt.jz
                  (fun r hr => fitRowB_sound p r (hla r hr)) (fun r hr => fitRowB_sound p r (hua r hr))
                  (fitRowB_sound p _ hja) wt.lows.length le_rfl st1 st2 _ hpo hT1
                rw [pairsOf_eq]
                simpa [List.append_assoc] using this
            obtain ⟨hT2, hF2⟩ := hpair
            have hfs : wt.fs H.nv = wt.val ++ pairsOf H.nv wt := rfl
            refine ⟨wt, rfl, ?_⟩
            refine ⟨?_, ?_, ?_⟩
            · rw [hT2.len, hfs]; simp
            · intro r hr'
              rw [hfs] at hr'
              rcases List.mem_append.1 hr' with h1 | h1
              · exact hF1 r h1
              · exact hF2 r h1
            · intro i hi
              have hlen' : st2.2 = (wt.fs H.nv).length := by rw [hT2.len, hfs]; simp
              have hlen : i < (wt.fs H.nv).length := by omega
              have := hT2.dig i hi
              rw [this]
              have e : ([] ++ wt.val.map (rowNatQ p) ++ (pairsOf H.nv wt).map (rowNatQ p)) = (wt.fs H.nv).map (rowNatQ p) := by
                rw [hfs]; simp
              rw [e, List.getD_eq_getElem _ _ (by simpa using hlen), List.getD_eq_getElem _ _ hlen]
              simp
        · rw [if_neg hc] at h; simp at h
    · rw [if_neg hL] at h; simp at h

def runChunkQ4 (H : Hdr) (p : Par) (fuel : ℕ) (toks : List ℕ) (T0 n0 : ℕ) : Bool :=
  runChunkQ2 (readWitQ3 H p) p fuel toks T0 n0

theorem runChunkQ4_sound (H : Hdr) (W L BE MB IB : ℕ) (hok : parOK (mkPar W L BE MB IB) = true)
    (fuel : ℕ) (toks : List ℕ) (T0 n0 : ℕ) (h : runChunkQ4 H (mkPar W L BE MB IB) fuel toks T0 n0 = true) :
    ∃ os : List OQ, (∀ x, Box x → Cell ((mkPar W L BE MB IB).L - 1) (rowsOf (mkPar W L BE MB IB) T0 n0) x →
        ∃ o ∈ os, OQholds (mkPar W L BE MB IB) o x) ∧ (∀ o ∈ os, OQok H o) := by
  have hp := pf_mk W L BE MB IB hok
  exact runChunkQ2_sound H _ hp _ (rdSound_readWitQ3 H _ hp) fuel toks T0 n0 h

end Delta5.N7acc.Q

#print axioms Delta5.N7acc.Q.pair_pack
#print axioms Delta5.N7acc.Q.rdSound_readWitQ3
#print axioms Delta5.N7acc.Q.runChunkQ4_sound
