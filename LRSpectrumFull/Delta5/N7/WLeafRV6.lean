import Mathlib
import LRSpectrumFull.Delta5.N7.WLeafRV5

/-!
# N7.WLeafRV6: pair facets without per-pair checks (RDSOUND_R5)

`pairInV`/`pairOutV` build the table of the `up_b - low_a - jf` rows from the packed lows/ups with no lane check of the pair row; the
soundness uses `rowFit_pr_of_small` and `pairR_eq_pack` (rows `a`, `b`, `jf` with `4 |coefficient| < beta`).
-/

namespace Delta5.N7acc.Q
open Delta5.N7acc

def pairInV (p : Par) (jz : Bool) (lowsN upsN : List ℕ) (jfP ia : ℕ) : ℕ → ℕ → ℕ × ℕ → ℕ × ℕ
  | 0, _, acc => acc
  | m + 1, ib, acc =>
    pairInV p jz lowsN upsN jfP ia m (ib + 1)
      (if (jz && Nat.beq ia ib) = true then acc
       else addRow p acc (Nat.add (pairR p (lowsN.getD ia 0) (upsN.getD ib 0) jfP) p.XL))

def pairOutV (p : Par) (jz : Bool) (lowsN upsN : List ℕ) (jfP nb : ℕ) : ℕ → ℕ → ℕ × ℕ → ℕ × ℕ
  | 0, _, acc => acc
  | n + 1, ia, acc =>
    pairOutV p jz lowsN upsN jfP nb n (ia + 1) (pairInV p jz lowsN upsN jfP ia nb 0 acc)

def rowsInS (nv : ℕ) (lows ups : List Row) (jf : Row) (jz : Bool) (ia : ℕ) : ℕ → ℕ → List Row
  | 0, _ => []
  | m + 1, ib =>
    (if jz = true ∧ ia = ib then [] else [pr nv (lows.getD ia []) (ups.getD ib []) jf]) ++ rowsInS nv lows ups jf jz ia m (ib + 1)

def rowsOutS (nv : ℕ) (lows ups : List Row) (jf : Row) (jz : Bool) (nb : ℕ) : ℕ → ℕ → List Row
  | 0, _ => []
  | n + 1, ia => rowsInS nv lows ups jf jz ia nb 0 ++ rowsOutS nv lows ups jf jz nb n (ia + 1)

lemma pairsOf_eq_S (nv : ℕ) (w : Wit) :
    pairsOf nv w = rowsOutS nv w.lows w.ups w.jf w.jz w.ups.length w.lows.length 0 := by
  have hin : ∀ (ia m ib : ℕ), (List.range' ib m).filterMap
      (fun ib => if ia = ib ∧ w.jz = true then none else some (pr nv (w.lows.getD ia []) (w.ups.getD ib []) w.jf))
      = rowsInS nv w.lows w.ups w.jf w.jz ia m ib := by
    intro ia m
    induction m with
    | zero => intro ib; simp [rowsInS]
    | succ m ih =>
      intro ib
      rw [List.range'_succ, List.filterMap_cons, rowsInS, ← ih (ib + 1)]
      by_cases hc : ia = ib ∧ w.jz = true
      · have hc' : w.jz = true ∧ ia = ib := ⟨hc.2, hc.1⟩
        simp [hc, hc']
      · have hc' : ¬ (w.jz = true ∧ ia = ib) := fun h => hc ⟨h.2, h.1⟩
        simp [hc, hc']
  have hout : ∀ (n ia : ℕ), (List.range' ia n).flatMap (fun ia => (List.range w.ups.length).filterMap
      (fun ib => if ia = ib ∧ w.jz = true then none else some (pr nv (w.lows.getD ia []) (w.ups.getD ib []) w.jf)))
      = rowsOutS nv w.lows w.ups w.jf w.jz w.ups.length n ia := by
    intro n
    induction n with
    | zero => intro ia; simp [rowsOutS]
    | succ n ih =>
      intro ia
      rw [List.range'_succ, List.flatMap_cons, rowsOutS, ← ih (ia + 1), List.range_eq_range', hin]
  unfold pairsOf
  rw [show List.range w.lows.length = List.range' 0 w.lows.length from List.range_eq_range']
  exact hout _ _

lemma pairInV_sound (p : Par) (hp : PF p) (nv : ℕ) (hL : p.L = nv + 1) (lows ups : List Row) (jf : Row) (jz : Bool) (ia : ℕ)
    (hia : ia < lows.length) (hlf : ∀ r ∈ lows, RowFit p r ∧ ∀ l < p.L, 4 * |cf r l| < (p.beta : ℤ))
    (huf : ∀ r ∈ ups, RowFit p r ∧ ∀ l < p.L, 4 * |cf r l| < (p.beta : ℤ))
    (hjf : RowFit p jf ∧ ∀ l < p.L, 4 * |cf jf l| < (p.beta : ℤ)) :
    ∀ m ib, ib + m ≤ ups.length → ∀ (acc : ℕ × ℕ) (xs : List ℕ),
      TabInv p acc.1 acc.2 xs →
      TabInv p (pairInV p jz (lows.map (packQ p)) (ups.map (packQ p)) (packQ p jf) ia m ib acc).1
          (pairInV p jz (lows.map (packQ p)) (ups.map (packQ p)) (packQ p jf) ia m ib acc).2
          (xs ++ (rowsInS nv lows ups jf jz ia m ib).map (rowNatQ p)) ∧
        ∀ r ∈ rowsInS nv lows ups jf jz ia m ib, RowFit p r := by
  intro m
  induction m with
  | zero =>
    intro ib _ acc xs hT
    simpa [pairInV, rowsInS] using hT
  | succ m ih =>
    intro ib hm acc xs hT
    have hib : ib < ups.length := by omega
    have hla : lows.getD ia [] ∈ lows := by
      rw [List.getD_eq_getElem _ _ hia]; exact List.getElem_mem hia
    have hub : ups.getD ib [] ∈ ups := by
      rw [List.getD_eq_getElem _ _ hib]; exact List.getElem_mem hib
    by_cases hsk : jz = true ∧ ia = ib
    · have hsk' : (jz && Nat.beq ia ib) = true := by simp [hsk.1, hsk.2]
      simp only [pairInV, rowsInS, if_pos hsk', if_pos hsk, List.nil_append]
      exact ih (ib + 1) (by omega) acc xs hT
    · have hsk' : ¬ (jz && Nat.beq ia ib) = true := by
        intro h; apply hsk; simp at h; exact ⟨h.1, h.2⟩
      simp only [pairInV, rowsInS, if_neg hsk', if_neg hsk]
      obtain ⟨hla1, hla2⟩ := hlf _ hla
      obtain ⟨hub1, hub2⟩ := huf _ hub
      obtain ⟨hjf1, hjf2⟩ := hjf
      have hfit := rowFit_pr_of_small p nv hL _ _ _ (fun l hl => hla2 l hl) (fun l hl => hub2 l hl) (fun l hl => hjf2 l hl)
      have hEq := pairR_eq_pack p hp nv hL _ _ _ hla1 hub1 hjf1 hfit
      have hx : Nat.add (pairR p ((lows.map (packQ p)).getD ia 0) ((ups.map (packQ p)).getD ib 0) (packQ p jf)) p.XL
          = rowNatQ p (pr nv (lows.getD ia []) (ups.getD ib []) jf) := by
        rw [getD_map_pack p lows ia hia, getD_map_pack p ups ib hib, hEq]; rfl
      have hlt := (validRow_rowNatQ p hp _ hfit).1
      have hT2 := tabInv_add p hp acc.1 acc.2 xs hT _ hlt
      rw [← hx] at hT2
      have hT3 : TabInv p (addRow p acc (Nat.add (pairR p ((lows.map (packQ p)).getD ia 0) ((ups.map (packQ p)).getD ib 0) (packQ p jf)) p.XL)).1
          (addRow p acc (Nat.add (pairR p ((lows.map (packQ p)).getD ia 0) ((ups.map (packQ p)).getD ib 0) (packQ p jf)) p.XL)).2
          (xs ++ [Nat.add (pairR p ((lows.map (packQ p)).getD ia 0) ((ups.map (packQ p)).getD ib 0) (packQ p jf)) p.XL]) := hT2
      obtain ⟨h1, h2⟩ := ih (ib + 1) (by omega) _ _ hT3
      refine ⟨?_, ?_⟩
      · have hlist : xs ++ List.map (rowNatQ p) ([pr nv (lows.getD ia []) (ups.getD ib []) jf] ++ rowsInS nv lows ups jf jz ia m (ib + 1))
            = (xs ++ [Nat.add (pairR p ((lows.map (packQ p)).getD ia 0) ((ups.map (packQ p)).getD ib 0) (packQ p jf)) p.XL])
                ++ List.map (rowNatQ p) (rowsInS nv lows ups jf jz ia m (ib + 1)) := by
          rw [hx]; simp
        rw [hlist]; exact h1
      · intro r hr
        rcases List.mem_append.1 hr with h | h
        · simp only [List.mem_singleton] at h; rw [h]; exact hfit
        · exact h2 r h

lemma pairOutV_sound (p : Par) (hp : PF p) (nv : ℕ) (hL : p.L = nv + 1) (lows ups : List Row) (jf : Row) (jz : Bool)
    (hlf : ∀ r ∈ lows, RowFit p r ∧ ∀ l < p.L, 4 * |cf r l| < (p.beta : ℤ))
    (huf : ∀ r ∈ ups, RowFit p r ∧ ∀ l < p.L, 4 * |cf r l| < (p.beta : ℤ))
    (hjf : RowFit p jf ∧ ∀ l < p.L, 4 * |cf jf l| < (p.beta : ℤ)) :
    ∀ n ia, ia + n ≤ lows.length → ∀ (acc : ℕ × ℕ) (xs : List ℕ),
      TabInv p acc.1 acc.2 xs →
      TabInv p (pairOutV p jz (lows.map (packQ p)) (ups.map (packQ p)) (packQ p jf) ups.length n ia acc).1
          (pairOutV p jz (lows.map (packQ p)) (ups.map (packQ p)) (packQ p jf) ups.length n ia acc).2
          (xs ++ (rowsOutS nv lows ups jf jz ups.length n ia).map (rowNatQ p)) ∧
        ∀ r ∈ rowsOutS nv lows ups jf jz ups.length n ia, RowFit p r := by
  intro n
  induction n with
  | zero =>
    intro ia _ acc xs hT
    simpa [pairOutV, rowsOutS] using hT
  | succ n ih =>
    intro ia hn acc xs hT
    obtain ⟨h1, h2⟩ := pairInV_sound p hp nv hL lows ups jf jz ia (by omega) hlf huf hjf ups.length 0
      (by omega) acc xs hT
    obtain ⟨h3, h4⟩ := ih (ia + 1) (by omega) _ _ h1
    simp only [pairOutV, rowsOutS]
    refine ⟨?_, ?_⟩
    · simpa [List.append_assoc] using h3
    · intro r hr
      rcases List.mem_append.1 hr with h | h
      · exact h2 r h
      · exact h4 r h

end Delta5.N7acc.Q

#print axioms Delta5.N7acc.Q.pairsOf_eq_S
#print axioms Delta5.N7acc.Q.pairOutV_sound
