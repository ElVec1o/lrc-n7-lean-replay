import Mathlib
import LRSpectrumFull.Delta5.N7.WLeafRV11

/-!
# N7.WLeafRD0: the direct dominance leaf `leafRD` and its semantic soundness (DIRECT_LEAF, 2027-01-02)

A leaf of a witness `wt` (kind 0) has facets `wt.val` (validity facets) and the pair facets `up_b - low_a - jf`.  The old lemma leaf
(`leafRAux`) checks every facet as a sum of three lemma rows.  The dominance leaf checks only

* for every `a < m`: `low_a <= low_(alpha a)` with `alpha a = A*[ia]` (one identity `r + L_a = L_alpha + Z`, `r` a lemma row),
* for every `b < m`: `U'_(beta b) <= U'_b` with `U'_b = up_b - jf` and `beta b = B*[ib]`,
* for every core pair `(A*[i], B*[j])`: `L_(A*[i]) <= U'_(B*[j])` (one identity with a lemma row),

and the validity facets `wt.val` with the old three-row check.  `dom_leaf` (WLeafRS3) is the chain
`L_a <= L_(alpha a) <= U'_(beta b) <= U'_b`, done here by hand on the cell.

The rows `L_a`, `U'_b` and the numbers `m = #lows`, `#val` are read from the facet table `FT` ABOVE its `nfs` facet digits
(the extended reader `readWitRD` of WLeafRD1 stores them there): digit `nfs` = `m`, digit `nfs + 1` = `#val`,
digits `nfs + 2 + i` = `L_i`, digits `nfs + 2 + m + i` = `U'_i`.  `ExtOK` is the semantic statement about these digits.
-/

namespace Delta5.N7acc.Q
open Delta5.N7acc

/-! ### the identity check and its meaning -/

/-- `r + D1 = D2 + Z` with `r` a genuine row of the lemma stack (slot `sl`, `>= XL`), `Z` the zero row -/
def idOK (p : Par) (K sl D1 D2 : ℕ) : Bool :=
  Nat.ble p.XL (rowK p K sl) &&
  Nat.beq (Nat.add (Nat.add (rowK p K sl) D1) (Nat.add p.bones p.XL))
          (Nat.add D2 (Nat.mul 2 (Nat.add p.bones p.XL)))

lemma idOK_sound (p : Par) (hp : PF p) (T K : ℕ) (hK : KOK p T K) (sl D1 D2 : ℕ)
    (h1 : ValidRow p D1) (h2 : ValidRow p D2) (h : idOK p K sl D1 D2 = true) :
    ∀ x, Box x → CellT p T x →
      evalRow (p.L - 1) (decRow p D1) x ≤ evalRow (p.L - 1) (decRow p D2) x := by
  intro x hx hcell
  unfold idOK at h
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, Nat.add_eq, Nat.mul_eq] at h
  obtain ⟨hge, hsum⟩ := h
  obtain ⟨hv, he⟩ := rowK_ok p hp K hK.1 sl hge
  have hlan := sum3_lanes p hp (rowK p K sl) D1 (p.bones + p.XL) D2 hv h1 (validRow_zero p hp) h2 hsum
  have hL1 := hp.hL1
  have hev : evalRow (p.L - 1) (decRow p D2) x =
      evalRow (p.L - 1) (decRow p (rowK p K sl)) x + evalRow (p.L - 1) (decRow p D1) x + evalRow (p.L - 1) [] x := by
    apply evalRow_add3
    intro t ht
    have htl : t < p.L := by omega
    rw [cf_decRow p _ t htl, cf_decRow p _ t htl, cf_decRow p _ t htl, cf_nil]
    have h' := hlan t htl
    rw [dg_zero_row p hp t htl] at h'
    have h'' : ((dg (2 ^ p.W) (rowK p K sl) t + dg (2 ^ p.W) D1 t + p.beta : ℕ) : ℤ)
        = ((dg (2 ^ p.W) D2 t + 2 * p.beta : ℕ) : ℤ) := by exact_mod_cast h'
    push_cast at h''
    linarith
  rw [hev, evalRow_nil]
  have := he x hx (hK.2 x hx hcell)
  linarith

/-! ### the three loops -/

/-- 16-bit field `i` of a packed token -/
def fld (S i : ℕ) : ℕ := Nat.mod (Nat.shiftRight S (Nat.mul 16 i)) 65536

/-- table digit of the extension row `i` (`i < m`: lows, `m + i`: the forms `up - jf`) -/
def xrow (p : Par) (FT nfs i : ℕ) : ℕ := facetQ p FT (Nat.add (Nat.add nfs 2) i)

/-- low side: `a`, slot, the image `alpha = A*[ia]`; checks `L_a <= L_alpha`; consumes 32 bits of `SA` per `a` -/
def chkA (p : Par) (K FT nfs nA m AS : ℕ) : ℕ → ℕ → ℕ → Option ℕ
  | 0, _, SA => some SA
  | n + 1, a, SA =>
    if (Nat.blt (Nat.mod SA 65536) nA && Nat.blt (fld AS (Nat.mod SA 65536)) m &&
        idOK p K (Nat.mod (Nat.shiftRight SA 16) 65536) (xrow p FT nfs a) (xrow p FT nfs (fld AS (Nat.mod SA 65536)))) = true
    then chkA p K FT nfs nA m AS n (Nat.succ a) (Nat.shiftRight SA 32) else none

/-- up side: `U'_(beta b) <= U'_b` -/
def chkB (p : Par) (K FT nfs nB m BS : ℕ) : ℕ → ℕ → ℕ → Option ℕ
  | 0, _, SB => some SB
  | n + 1, b, SB =>
    if (Nat.blt (Nat.mod SB 65536) nB && Nat.blt (fld BS (Nat.mod SB 65536)) m &&
        idOK p K (Nat.mod (Nat.shiftRight SB 16) 65536) (xrow p FT nfs (Nat.add m (fld BS (Nat.mod SB 65536))))
          (xrow p FT nfs (Nat.add m b))) = true
    then chkB p K FT nfs nB m BS n (Nat.succ b) (Nat.shiftRight SB 32) else none

/-- core row of `(xa, B*[j])` for `j = j0 ..` -/
def chkCin (p : Par) (K FT nfs m BS xa : ℕ) : ℕ → ℕ → ℕ → Option ℕ
  | 0, _, SC => some SC
  | n + 1, j, SC =>
    if (Nat.blt (fld BS j) m &&
        idOK p K (Nat.mod SC 65536) (xrow p FT nfs xa) (xrow p FT nfs (Nat.add m (fld BS j)))) = true
    then chkCin p K FT nfs m BS xa n (Nat.succ j) (Nat.shiftRight SC 16) else none

/-- core rows of all pairs `(A*[i], B*[j])` -/
def chkC (p : Par) (K FT nfs m AS BS nB : ℕ) : ℕ → ℕ → ℕ → Option ℕ
  | 0, _, SC => some SC
  | n + 1, i, SC =>
    if Nat.blt (fld AS i) m = true then
      match chkCin p K FT nfs m BS (fld AS i) nB 0 SC with
      | none => none
      | some SC' => chkC p K FT nfs m AS BS nB n (Nat.succ i) SC'
    else none

/-- the dominance leaf; `S` is the leaf token shifted right by 32 (the nonce) -/
def leafRD (p : Par) (K FT cm nfs S : ℕ) : Bool :=
  match chkA p K FT nfs (fld S 0) (facetQ p FT nfs) (Nat.shiftRight S 32) (facetQ p FT nfs) 0
      (Nat.shiftRight (Nat.shiftRight (Nat.shiftRight S 32) (Nat.mul 16 (fld S 0))) (Nat.mul 16 (fld S 1))) with
  | none => false
  | some SB =>
    match chkB p K FT nfs (fld S 1) (facetQ p FT nfs)
        (Nat.shiftRight (Nat.shiftRight S 32) (Nat.mul 16 (fld S 0))) (facetQ p FT nfs) 0 SB with
    | none => false
    | some SC =>
      match chkC p K FT nfs (facetQ p FT nfs) (Nat.shiftRight S 32)
          (Nat.shiftRight (Nat.shiftRight S 32) (Nat.mul 16 (fld S 0))) (fld S 1) (fld S 0) 0 SC with
      | none => false
      | some SV => leafRAux p K FT cm (facetQ p FT (Nat.succ nfs)) 0 SV

/-! ### semantic soundness of the loops -/

lemma chkA_sound (p : Par) (hp : PF p) (T K FT nfs m : ℕ) (hK : KOK p T K) (Lr : ℕ → List ℤ) (nA AS : ℕ) (hL : ∀ i < m, xrow p FT nfs i = rowNatQ p (Lr i) ∧ RowFit p (Lr i)) :
    ∀ n a SA SA', chkA p K FT nfs nA m AS n a SA = some SA' → a + n ≤ m →
      ∀ a', a ≤ a' → a' < a + n → ∃ i < nA, fld AS i < m ∧
        ∀ x, Box x → CellT p T x → evalRow (p.L - 1) (Lr a') x ≤ evalRow (p.L - 1) (Lr (fld AS i)) x := by
  intro n
  induction n with
  | zero => intro a SA SA' _ _ a' h1 h2; omega
  | succ n ih =>
    intro a SA SA' h hle a' h1 h2
    unfold chkA at h
    by_cases hc : (Nat.blt (Nat.mod SA 65536) nA && Nat.blt (fld AS (Nat.mod SA 65536)) m &&
        idOK p K (Nat.mod (Nat.shiftRight SA 16) 65536) (xrow p FT nfs a) (xrow p FT nfs (fld AS (Nat.mod SA 65536)))) = true
    · rw [if_pos hc] at h
      rcases Nat.eq_or_lt_of_le h1 with heq | hlt
      · rw [← heq]
        simp only [Bool.and_eq_true, Nat.blt_eq] at hc
        obtain ⟨⟨hia, hal⟩, hid⟩ := hc
        obtain ⟨e1, f1⟩ := hL a (by omega)
        obtain ⟨e2, f2⟩ := hL _ hal
        have v1 := validRow_rowNatQ p hp _ f1
        have v2 := validRow_rowNatQ p hp _ f2
        rw [← e1] at v1
        rw [← e2] at v2
        refine ⟨_, hia, hal, ?_⟩
        intro x hx hcell
        have := idOK_sound p hp T K hK _ _ _ v1 v2 hid x hx hcell
        rw [e1, e2, decRow_rowNatQ p hp _ f1, decRow_rowNatQ p hp _ f2] at this
        exact this
      · exact ih (Nat.succ a) _ SA' h (by omega) a' hlt (by omega)
    · rw [if_neg hc] at h; simp at h

lemma chkB_sound (p : Par) (hp : PF p) (T K FT nfs m : ℕ) (hK : KOK p T K) (Ur : ℕ → List ℤ) (nB BS : ℕ) (hU : ∀ i < m, xrow p FT nfs (m + i) = rowNatQ p (Ur i) ∧ RowFit p (Ur i)) :
    ∀ n b SB SB', chkB p K FT nfs nB m BS n b SB = some SB' → b + n ≤ m →
      ∀ b', b ≤ b' → b' < b + n → ∃ j < nB, fld BS j < m ∧
        ∀ x, Box x → CellT p T x → evalRow (p.L - 1) (Ur (fld BS j)) x ≤ evalRow (p.L - 1) (Ur b') x := by
  intro n
  induction n with
  | zero => intro b SB SB' _ _ b' h1 h2; omega
  | succ n ih =>
    intro b SB SB' h hle b' h1 h2
    unfold chkB at h
    by_cases hc : (Nat.blt (Nat.mod SB 65536) nB && Nat.blt (fld BS (Nat.mod SB 65536)) m &&
        idOK p K (Nat.mod (Nat.shiftRight SB 16) 65536) (xrow p FT nfs (Nat.add m (fld BS (Nat.mod SB 65536))))
          (xrow p FT nfs (Nat.add m b))) = true
    · rw [if_pos hc] at h
      rcases Nat.eq_or_lt_of_le h1 with heq | hlt
      · rw [← heq]
        simp only [Bool.and_eq_true, Nat.blt_eq, Nat.add_eq] at hc
        obtain ⟨⟨hjb, hbe⟩, hid⟩ := hc
        obtain ⟨e1, f1⟩ := hU _ hbe
        obtain ⟨e2, f2⟩ := hU b (by omega)
        have v1 := validRow_rowNatQ p hp _ f1
        have v2 := validRow_rowNatQ p hp _ f2
        rw [← e1] at v1
        rw [← e2] at v2
        refine ⟨_, hjb, hbe, ?_⟩
        intro x hx hcell
        have := idOK_sound p hp T K hK _ _ _ v1 v2 hid x hx hcell
        rw [e1, e2, decRow_rowNatQ p hp _ f1, decRow_rowNatQ p hp _ f2] at this
        exact this
      · exact ih (Nat.succ b) _ SB' h (by omega) b' hlt (by omega)
    · rw [if_neg hc] at h; simp at h

lemma chkCin_sound (p : Par) (hp : PF p) (T K FT nfs m : ℕ) (hK : KOK p T K) (Lr Ur : ℕ → List ℤ) (BS xa : ℕ) (hxa : xa < m) (hL : ∀ i < m, xrow p FT nfs i = rowNatQ p (Lr i) ∧ RowFit p (Lr i))
    (hU : ∀ i < m, xrow p FT nfs (m + i) = rowNatQ p (Ur i) ∧ RowFit p (Ur i)) :
    ∀ n j SC SC', chkCin p K FT nfs m BS xa n j SC = some SC' →
      ∀ j', j ≤ j' → j' < j + n → fld BS j' < m ∧
        ∀ x, Box x → CellT p T x → evalRow (p.L - 1) (Lr xa) x ≤ evalRow (p.L - 1) (Ur (fld BS j')) x := by
  intro n
  induction n with
  | zero => intro j SC SC' _ j' h1 h2; omega
  | succ n ih =>
    intro j SC SC' h j' h1 h2
    unfold chkCin at h
    by_cases hc : (Nat.blt (fld BS j) m &&
        idOK p K (Nat.mod SC 65536) (xrow p FT nfs xa) (xrow p FT nfs (Nat.add m (fld BS j)))) = true
    · rw [if_pos hc] at h
      rcases Nat.eq_or_lt_of_le h1 with heq | hlt
      · rw [← heq]
        simp only [Bool.and_eq_true, Nat.blt_eq, Nat.add_eq] at hc
        obtain ⟨hbe, hid⟩ := hc
        obtain ⟨e1, f1⟩ := hL xa hxa
        obtain ⟨e2, f2⟩ := hU _ hbe
        have v1 := validRow_rowNatQ p hp _ f1
        have v2 := validRow_rowNatQ p hp _ f2
        rw [← e1] at v1
        rw [← e2] at v2
        refine ⟨hbe, ?_⟩
        intro x hx hcell
        have := idOK_sound p hp T K hK _ _ _ v1 v2 hid x hx hcell
        rw [e1, e2, decRow_rowNatQ p hp _ f1, decRow_rowNatQ p hp _ f2] at this
        exact this
      · exact ih (Nat.succ j) _ SC' h j' hlt (by omega)
    · rw [if_neg hc] at h; simp at h

lemma chkC_sound (p : Par) (hp : PF p) (T K FT nfs m : ℕ) (hK : KOK p T K) (Lr Ur : ℕ → List ℤ) (AS BS nB : ℕ) (hL : ∀ i < m, xrow p FT nfs i = rowNatQ p (Lr i) ∧ RowFit p (Lr i))
    (hU : ∀ i < m, xrow p FT nfs (m + i) = rowNatQ p (Ur i) ∧ RowFit p (Ur i)) :
    ∀ n i SC SC', chkC p K FT nfs m AS BS nB n i SC = some SC' →
      ∀ i', i ≤ i' → i' < i + n → fld AS i' < m ∧ ∀ j < nB, fld BS j < m ∧
        ∀ x, Box x → CellT p T x →
          evalRow (p.L - 1) (Lr (fld AS i')) x ≤ evalRow (p.L - 1) (Ur (fld BS j)) x := by
  intro n
  induction n with
  | zero => intro i SC SC' _ i' h1 h2; omega
  | succ n ih =>
    intro i SC SC' h i' h1 h2
    unfold chkC at h
    by_cases hb : Nat.blt (fld AS i) m = true
    · rw [if_pos hb] at h
      have hb' : fld AS i < m := Nat.blt_eq ▸ hb
      cases hin : chkCin p K FT nfs m BS (fld AS i) nB 0 SC with
      | none => rw [hin] at h; simp at h
      | some SC1 =>
        rw [hin] at h
        simp only [] at h
        rcases Nat.eq_or_lt_of_le h1 with heq | hlt
        · rw [← heq]
          refine ⟨hb', fun j hj => ?_⟩
          exact chkCin_sound p hp T K FT nfs m hK Lr Ur BS _ hb' hL hU nB 0 SC SC1 hin j (by omega) (by omega)
        · exact ih (Nat.succ i) SC1 SC' h i' hlt (by omega)
    · rw [if_neg hb] at h; simp at h


/-! ### the semantic statement about the extension digits -/

/-- the zero row of the frame -/
def zrow (nv : ℕ) : Row := mk nv fun _ => 0

/-- the form `up - jf` -/
def upF (nv : ℕ) (b jf : Row) : Row := pr nv (zrow nv) b jf

/-- what the reader `readWitRD` promises about the digits of `FT` above the `nfs` facet digits -/
structure ExtOK (p : Par) (nv : ℕ) (FT nfs : ℕ) (wt : Wit) : Prop where
  hm : facetQ p FT nfs = wt.lows.length
  hmu : wt.ups.length = wt.lows.length
  hv : facetQ p FT (Nat.succ nfs) = wt.val.length
  low : ∀ i < wt.lows.length, xrow p FT nfs i = rowNatQ p (wt.lows.getD i []) ∧ RowFit p (wt.lows.getD i [])
  up : ∀ i < wt.lows.length, xrow p FT nfs (wt.lows.length + i) = rowNatQ p (upF nv (wt.ups.getD i []) wt.jf) ∧
    RowFit p (upF nv (wt.ups.getD i []) wt.jf)

lemma eval_upF (nv : ℕ) (a b jf : Row) (x : ℕ → ℝ) :
    evalRow nv (pr nv a b jf) x = evalRow nv (upF nv b jf) x - evalRow nv a x := by
  have h := evalRow_add3 nv (upF nv b jf) (pr nv a b jf) a [] (fun t ht => by
    unfold upF zrow pr
    rw [cf_mk _ _ _ ht, cf_mk _ _ _ ht, cf_mk _ _ _ ht, cf_nil]
    simp
    ring) x
  rw [evalRow_nil] at h
  linarith

/-- pair facets lie in `lows x ups` -/
lemma mem_pairsOf_idx (nv : ℕ) (w : Wit) (f : Row) (hf : f ∈ pairsOf nv w) :
    ∃ ia < w.lows.length, ∃ ib < w.ups.length, f = pr nv (w.lows.getD ia []) (w.ups.getD ib []) w.jf := by
  unfold pairsOf at hf
  simp only [List.mem_flatMap, List.mem_filterMap, List.mem_range] at hf
  obtain ⟨ia, hia, ib, hib, h⟩ := hf
  by_cases hc : ia = ib ∧ w.jz = true
  · rw [if_pos hc] at h; simp at h
  · rw [if_neg hc] at h
    simp only [Option.some.injEq] at h
    exact ⟨ia, hia, ib, hib, h.symm⟩

/-- THE SOUNDNESS OF THE DOMINANCE LEAF: every facet of the witness is `>= 0` on the cell -/
theorem leafRD_sound (p : Par) (hp : PF p) (nv : ℕ) (hL : p.L = nv + 1) (FT nfs : ℕ) (wt : Wit)
    (hft : FTok p FT nfs (wt.fs nv)) (hex : ExtOK p nv FT nfs wt) (T cm : ℕ) (hT : ValidT p T) (K : ℕ) (hK : KOK p T K)
    (hc : ∀ j < nfs, cm.testBit j = true → ∀ x, Box x → CellT p T x → 0 ≤ evalRow (p.L - 1) ((wt.fs nv).getD j []) x)
    (S : ℕ) (h : leafRD p K FT cm nfs S = true) :
    ∀ x, Box x → CellT p T x → ∀ f ∈ wt.fs nv, 0 ≤ evalRow (p.L - 1) f x := by
  intro x hx hcell f hf
  have hnv : p.L - 1 = nv := by omega
  set m := wt.lows.length with hmdef
  have hm : facetQ p FT nfs = m := hex.hm
  have hv : facetQ p FT (Nat.succ nfs) = wt.val.length := hex.hv
  unfold leafRD at h
  rw [hm] at h
  rw [hv] at h
  have hL' : ∀ i < m, xrow p FT nfs i = rowNatQ p (wt.lows.getD i []) ∧ RowFit p (wt.lows.getD i []) := hex.low
  have hU' : ∀ i < m, xrow p FT nfs (m + i) = rowNatQ p (upF nv (wt.ups.getD i []) wt.jf) ∧
      RowFit p (upF nv (wt.ups.getD i []) wt.jf) := hex.up
  cases hA : chkA p K FT nfs (fld S 0) m (Nat.shiftRight S 32) m 0
      (Nat.shiftRight (Nat.shiftRight (Nat.shiftRight S 32) (Nat.mul 16 (fld S 0))) (Nat.mul 16 (fld S 1))) with
  | none => rw [hA] at h; simp at h
  | some SB =>
    rw [hA] at h
    simp only [] at h
    cases hB : chkB p K FT nfs (fld S 1) m (Nat.shiftRight (Nat.shiftRight S 32) (Nat.mul 16 (fld S 0))) m 0 SB with
    | none => rw [hB] at h; simp at h
    | some SC =>
      rw [hB] at h
      simp only [] at h
      cases hC : chkC p K FT nfs m (Nat.shiftRight S 32)
          (Nat.shiftRight (Nat.shiftRight S 32) (Nat.mul 16 (fld S 0))) (fld S 1) (fld S 0) 0 SC with
      | none => rw [hC] at h; simp at h
      | some SV =>
        rw [hC] at h
        simp only [] at h
        have hlen := hft.len
        have hfs : wt.fs nv = wt.val ++ pairsOf nv wt := rfl
        rcases List.mem_append.1 (hfs ▸ hf) with hfv | hfp
        · -- validity facets: the old three-row check
          have hnval : wt.val.length ≤ nfs := by
            rw [hlen, hfs, List.length_append]; omega
          have hl := leafRAux_sound p hp FT nfs (wt.fs nv) hft T cm hT K hK hc wt.val.length 0 SV h (by omega)
          obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hfv
          have := hl x hx hcell j (Nat.zero_le _) (by omega)
          have e : (wt.fs nv).getD j [] = wt.val[j] := by
            rw [hfs, List.getD_append _ _ _ _ hj, List.getD_eq_getElem _ _ hj]
          rw [e] at this
          rw [hnv] at this
          rw [hnv]; exact this
        · obtain ⟨ia, hia, ib, hib, rfl⟩ := mem_pairsOf_idx nv wt f hfp
          have hib' : ib < m := by have := hex.hmu; omega
          rw [hnv, eval_upF]
          -- dominance chain
          obtain ⟨i, hiA, hal, hAi⟩ := chkA_sound p hp T K FT nfs m hK (fun i => wt.lows.getD i []) (fld S 0) _ hL' m 0 _ _ hA (by omega) ia
            (Nat.zero_le _) (by omega)
          obtain ⟨j, hjB, hbe, hBj⟩ := chkB_sound p hp T K FT nfs m hK (fun i => upF nv (wt.ups.getD i []) wt.jf) (fld S 1) _ hU' m 0 _ _ hB (by omega) ib
            (Nat.zero_le _) (by omega)
          obtain ⟨_, hCij⟩ := chkC_sound p hp T K FT nfs m hK (fun i => wt.lows.getD i []) (fun i => upF nv (wt.ups.getD i []) wt.jf) _ _ (fld S 1) hL' hU' (fld S 0) 0 _ _ hC i
            (Nat.zero_le _) (by omega)
          obtain ⟨_, hcore⟩ := hCij j hjB
          have e1 := hAi x hx hcell
          have e2 := hBj x hx hcell
          have e3 := hcore x hx hcell
          rw [hnv] at e1 e2 e3
          linarith

end Delta5.N7acc.Q

#print axioms Delta5.N7acc.Q.idOK_sound
#print axioms Delta5.N7acc.Q.leafRD_sound
