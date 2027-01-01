import Mathlib
import LRSpectrumFull.Delta5.N7.WLeafRD0

/-!
# N7.WLeafRD1: the extended packed reader `readWitRD` and its soundness (DIRECT_LEAF, 2027-01-02)

`readWitRD` is `readWitRV` (WLeafRV9) with the extension digits of `WLeafRD0` appended to the facet table ABOVE the `nfs` facet digits:
digit `nfs` = `m` (number of lows), digit `nfs+1` = number of validity facets, digits `nfs+2+i` = `rowNatQ (low_i)`,
digits `nfs+2+m+i` = `rowNatQ (up_i - jf)`.  The returned facet count `nfs` is the old one, so `FTok` is unchanged; `ExtOK` says what the
extension digits mean.  Two runtime guards (`m < X`, `#val < X`, `#ups = #lows`) make the extension digits digits.
-/

namespace Delta5.N7acc.Q
open Delta5.N7acc

/-! ### appending rows to a table -/

def appendRows (p : Par) : List ℕ → ℕ × ℕ → ℕ × ℕ
  | [], st => st
  | x :: xs, st => appendRows p xs (addRow p st x)

lemma appendRows_sound (p : Par) (hp : PF p) : ∀ (ex : List ℕ) (st : ℕ × ℕ) (xs : List ℕ),
    TabInv p st.1 st.2 xs → (∀ x ∈ ex, x < p.X) →
      TabInv p (appendRows p ex st).1 (appendRows p ex st).2 (xs ++ ex) := by
  intro ex
  induction ex with
  | nil => intro st xs h _; simpa [appendRows] using h
  | cons x ex ih =>
    intro st xs h hx
    have h1 := tabInv_add p hp st.1 st.2 xs h x (hx x (List.mem_cons_self))
    have h2 := ih (addRow p st x) (xs ++ [x]) (by simpa using h1) (fun y hy => hx y (List.mem_cons_of_mem _ hy))
    simpa [appendRows, List.append_assoc] using h2

/-- the extension digits, computed from the packed lows / ups / jump -/
def extRows (p : Par) (lowsN upsN : List ℕ) (jfP nval : ℕ) : List ℕ :=
  lowsN.length :: nval ::
    (lowsN.map (fun x => Nat.add x p.XL) ++ upsN.map (fun u => Nat.add (pairR p p.bones u jfP) p.XL))

/-- the same digits, semantically -/
def extSem (p : Par) (nv : ℕ) (lows ups : List Row) (jf : Row) (nval : ℕ) : List ℕ :=
  lows.length :: nval :: (lows.map (rowNatQ p) ++ ups.map (fun b => rowNatQ p (upF nv b jf)))

lemma packQ_zrow (p : Par) (hp : PF p) (nv : ℕ) (hL : p.L = nv + 1) : p.bones = packQ p (zrow nv) := by
  have hfit : RowFit p (zrow nv) := by
    refine ⟨?_, fun l hl => ?_⟩
    · unfold zrow mk; simp [hL]
    · have : l < nv + 1 := by omega
      unfold zrow; rw [cf_mk _ _ _ this]
      have : (0 : ℤ) < p.beta := by rw [hp.hbeta]; push_cast; positivity
      simpa using this
  apply pack_eq p hp _ hfit
  have : lzR p (zrow nv) = 0 := by
    unfold lzR
    apply Finset.sum_eq_zero
    intro l hl
    have : l < nv + 1 := by have := Finset.mem_range.1 hl; omega
    unfold zrow; rw [cf_mk _ _ _ this]; simp
  rw [this]; ring

lemma extRows_eq (p : Par) (hp : PF p) (nv : ℕ) (hL : p.L = nv + 1) (lows ups : List Row) (jf : Row)
    (huf : ∀ r ∈ ups, RowFit p r ∧ ∀ l < p.L, 4 * |cf r l| < (p.beta : ℤ))
    (hjf : RowFit p jf ∧ ∀ l < p.L, 4 * |cf jf l| < (p.beta : ℤ)) (nval : ℕ) :
    extRows p (lows.map (packQ p)) (ups.map (packQ p)) (packQ p jf) nval = extSem p nv lows ups jf nval := by
  unfold extRows extSem
  simp only [List.length_map]
  congr 2
  congr 1
  · rw [List.map_map]; rfl
  · rw [List.map_map]
    apply List.map_congr_left
    intro b hb
    obtain ⟨hb1, hb2⟩ := huf b hb
    have hz : RowFit p (zrow nv) ∧ ∀ l < p.L, 4 * |cf (zrow nv) l| < (p.beta : ℤ) := by
      have hb0 : (0 : ℤ) < p.beta := by rw [hp.hbeta]; push_cast; positivity
      refine ⟨⟨?_, fun l hl => ?_⟩, fun l hl => ?_⟩
      · unfold zrow mk; simp [hL]
      · have : l < nv + 1 := by omega
        unfold zrow; rw [cf_mk _ _ _ this]; simpa using hb0
      · have : l < nv + 1 := by omega
        unfold zrow; rw [cf_mk _ _ _ this]; simpa using hb0
    have hfit := rowFit_pr_of_small p nv hL (zrow nv) b jf hz.2 hb2 hjf.2
    have hEq := pairR_eq_pack p hp nv hL (zrow nv) b jf hz.1 hb1 hjf.1 hfit
    simp only [Function.comp, rowNatQ_eq]
    rw [packQ_zrow p hp nv hL, hEq]; rfl

lemma extSem_small (p : Par) (hp : PF p) (nv : ℕ) (hL : p.L = nv + 1) (lows ups : List Row) (jf : Row)
    (hlf : ∀ r ∈ lows, RowFit p r ∧ ∀ l < p.L, 4 * |cf r l| < (p.beta : ℤ))
    (huf : ∀ r ∈ ups, RowFit p r ∧ ∀ l < p.L, 4 * |cf r l| < (p.beta : ℤ))
    (hjf : RowFit p jf ∧ ∀ l < p.L, 4 * |cf jf l| < (p.beta : ℤ)) (nval : ℕ)
    (hm : lows.length < p.X) (hv : nval < p.X) :
    (∀ x ∈ extSem p nv lows ups jf nval, x < p.X) ∧ (∀ b ∈ ups, RowFit p (upF nv b jf)) := by
  have hb0 : (0 : ℤ) < p.beta := by rw [hp.hbeta]; push_cast; positivity
  have hz : ∀ l < p.L, 4 * |cf (zrow nv) l| < (p.beta : ℤ) := by
    intro l hl
    have : l < nv + 1 := by omega
    unfold zrow; rw [cf_mk _ _ _ this]; simpa using hb0
  have hup : ∀ b ∈ ups, RowFit p (upF nv b jf) := fun b hb =>
    rowFit_pr_of_small p nv hL (zrow nv) b jf hz (huf b hb).2 hjf.2
  refine ⟨?_, hup⟩
  intro x hx
  unfold extSem at hx
  simp only [List.mem_cons, List.mem_append, List.mem_map] at hx
  rcases hx with rfl | rfl | ⟨r, hr, rfl⟩ | ⟨b, hb, rfl⟩
  · exact hm
  · exact hv
  · exact (validRow_rowNatQ p hp r (hlf r hr).1).1
  · exact (validRow_rowNatQ p hp _ (hup b hb)).1

/-! ### the reader -/

def k0D (H : Hdr) (p : Par) (bid k w : ℕ) (ms : List ℕ) : Option (ℕ × ℕ) :=
  match H.wins[w]? with
  | none => none
  | some (j, a8, b8) =>
    if (Nat.blt k H.n && ms.all (tokOK p H.sc.toNat j.toNat)) = true then
      let sc := H.sc.toNat
      let jj := Nat.mul sc j.toNat
      let jv := jvP H p sc bid k
      let jf := jv.1
      let lowsN := addI p.bones a8 (unitQ p 0) :: lowList H p sc jj ms 0
      let upsN := addI p.bones b8 (unitQ p 0) :: upList H p sc jj ms 0
      if (Nat.blt lowsN.length p.X && Nat.blt jv.2.2 p.X && Nat.beq upsN.length lowsN.length) = true then
        some ((appendRows p (extRows p lowsN upsN (Nat.add p.bones jf) jv.2.2)
                (pairOutV p (Nat.beq jf 0) lowsN upsN (Nat.add p.bones jf) upsN.length lowsN.length 0 (jv.2.1, jv.2.2))).1,
              (pairOutV p (Nat.beq jf 0) lowsN upsN (Nat.add p.bones jf) upsN.length lowsN.length 0 (jv.2.1, jv.2.2)).2)
      else none
    else none

def readWitRD (H : Hdr) (p : Par) : List ℕ → Option (ℕ × ℕ × List ℕ)
  | [] => none
  | kind :: ts =>
    if kind = 0 then
      match ts with
      | bid :: k :: w :: ts' =>
        match readNats k ts' with
        | none => none
        | some (ms, ts'') =>
          match k0D H p bid k w ms with
          | none => none
          | some (FT, nf) => some (FT, nf, ts'')
      | _ => none
    else none

def RdSoundD (H : Hdr) (p : Par) (rd : List ℕ → Option (ℕ × ℕ × List ℕ)) : Prop :=
  ∀ ts FT nfs ts', rd ts = some (FT, nfs, ts') →
    ∃ wt, readWit H ts = some (wt, ts') ∧ FTok p FT nfs (wt.fs H.nv) ∧ ExtOK p H.nv FT nfs wt


lemma getD_map_rowNatQ (p : Par) (l : List Row) (i : ℕ) (hi : i < l.length) :
    (l.map (rowNatQ p)).getD i 0 = rowNatQ p (l.getD i []) := by
  rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getD_eq_getElem _ _ hi]; simp

lemma ext_final (p : Par) (hp : PF p) (nv : ℕ) (hL : p.L = nv + 1) (val lows ups : List Row) (jf : Row) (jz : Bool)
    (hfit : ∀ r ∈ (Wit.mk val lows ups jf jz).fs nv, RowFit p r)
    (hlf : ∀ r ∈ lows, RowFit p r ∧ ∀ l < p.L, 4 * |cf r l| < (p.beta : ℤ))
    (huf : ∀ r ∈ ups, RowFit p r ∧ ∀ l < p.L, 4 * |cf r l| < (p.beta : ℤ))
    (hjf : RowFit p jf ∧ ∀ l < p.L, 4 * |cf jf l| < (p.beta : ℤ)) (nv0 : ℕ) (hnv0 : nv0 = val.length)
    (hm : lows.length < p.X) (hv : nv0 < p.X) (hmu : ups.length = lows.length)
    (st : ℕ × ℕ) (hT : TabInv p st.1 st.2 (((Wit.mk val lows ups jf jz).fs nv).map (rowNatQ p))) :
    FTok p (appendRows p (extSem p nv lows ups jf nv0) st).1 st.2 ((Wit.mk val lows ups jf jz).fs nv) ∧
    ExtOK p nv (appendRows p (extSem p nv lows ups jf nv0) st).1 st.2 (Wit.mk val lows ups jf jz) := by
  obtain ⟨hsm, hupfit⟩ := extSem_small p hp nv hL lows ups jf hlf huf hjf nv0 hm hv
  have hT2 := appendRows_sound p hp _ st _ hT hsm
  generalize hFT2 : (appendRows p (extSem p nv lows ups jf nv0) st).1 = FT2 at hT2 ⊢
  generalize hc2 : (appendRows p (extSem p nv lows ups jf nv0) st).2 = c2 at hT2
  generalize hfsd : (Wit.mk val lows ups jf jz).fs nv = fs at hT hfit hT2 ⊢
  have hlenfs : st.2 = fs.length := by simpa using hT.len
  have hc2' : c2 = fs.length + (2 + lows.length + ups.length) := by
    have := hT2.len
    simp only [List.length_append, List.length_map, extSem, List.length_cons] at this
    omega
  have hdig : ∀ i < c2, facetQ p FT2 i = ((fs.map (rowNatQ p)) ++ extSem p nv lows ups jf nv0).getD i 0 := by
    intro i hi
    rw [facetQ_eq p hp]
    exact hT2.dig i hi
  have hex : ∀ k, k < 2 + lows.length + ups.length → facetQ p FT2 (fs.length + k) = (extSem p nv lows ups jf nv0).getD k 0 := by
    intro k hk
    rw [hdig _ (by omega)]
    rw [List.getD_append_right _ _ _ _ (by simp)]
    simp
  refine ⟨⟨hlenfs, hfit, ?_⟩, ?_⟩
  · intro i hi
    have hi' : i < fs.length := by omega
    have := hdig i (by omega)
    rw [facetQ_eq p hp] at this
    unfold dgT at this
    rw [this, List.getD_append _ _ _ _ (by simpa using hi'), getD_map_rowNatQ p fs i hi']
  · have hL2 : 2 + lows.length + ups.length = 2 + lows.length + lows.length := by omega
    refine ⟨?_, hmu, ?_, ?_, ?_⟩
    · rw [hlenfs]
      have := hex 0 (by omega)
      simpa [extSem] using this
    · rw [hlenfs, ← Nat.add_one]
      have := hex 1 (by omega)
      rw [hnv0] at this
      simpa [extSem] using this
    · intro i hi
      change i < lows.length at hi
      refine ⟨?_, (hlf _ (by rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi)).1⟩
      unfold xrow
      simp only [Nat.add_eq]
      rw [hlenfs, show fs.length + 2 + i = fs.length + (2 + i) from by omega, hex (2 + i) (by omega)]
      simp only [extSem]
      rw [show 2 + i = i + 1 + 1 from by omega, List.getD_cons_succ, List.getD_cons_succ,
        List.getD_append _ _ _ _ (by simpa using hi), getD_map_rowNatQ p lows i hi]
    · intro i hi
      change i < lows.length at hi
      have hiu : i < ups.length := by omega
      have hmem : ups.getD i [] ∈ ups := by rw [List.getD_eq_getElem _ _ hiu]; exact List.getElem_mem hiu
      refine ⟨?_, hupfit _ hmem⟩
      unfold xrow
      simp only [Nat.add_eq]
      rw [hlenfs, show fs.length + 2 + (lows.length + i) = fs.length + (2 + (lows.length + i)) from by omega,
        hex (2 + (lows.length + i)) (by omega)]
      simp only [extSem]
      rw [show 2 + (lows.length + i) = (lows.length + i) + 1 + 1 from by omega, List.getD_cons_succ, List.getD_cons_succ]
      rw [List.getD_append_right _ _ _ _ (by simp)]
      simp only [List.length_map, Nat.add_sub_cancel_left]
      rw [List.getD_eq_getElem _ _ (by simpa using hiu), List.getD_eq_getElem _ _ hiu]
      simp

theorem rdSound_readWitRD (H : Hdr) (p : Par) (hp : PF p) (hH : hdrOKV H p = true) : RdSoundD H p (readWitRD H p) := by
  have hf := hdrOKV_facts H p hH
  intro ts FT nfs ts' h
  rcases ts with _ | ⟨kind, ts0⟩
  · simp [readWitRD] at h
  simp only [readWitRD] at h
  by_cases hk0 : kind = 0
  swap
  · simp [hk0] at h
  subst hk0
  simp only [if_true] at h
  rcases ts0 with _ | ⟨bid, _ | ⟨k, _ | ⟨w, ts1⟩⟩⟩
  · simp at h
  · simp at h
  · simp at h
  dsimp only at h
  cases hr : readNats k ts1 with
  | none => rw [hr] at h; simp at h
  | some r =>
    obtain ⟨ms, ts2⟩ := r
    rw [hr] at h
    dsimp only at h
    cases hk : k0D H p bid k w ms with
    | none => rw [hk] at h; simp at h
    | some r2 =>
      obtain ⟨FT0, nf0⟩ := r2
      rw [hk] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      unfold k0D at hk
      cases hw : H.wins[w]? with
      | none => rw [hw] at hk; simp at hk
      | some wv =>
        obtain ⟨j, a8, b8⟩ := wv
        rw [hw] at hk
        simp only [] at hk
        by_cases hchk : (Nat.blt k H.n && ms.all (tokOK p H.sc.toNat j.toNat)) = true
        · rw [if_pos hchk] at hk
          split at hk
          swap
          · simp at hk
          rename_i hg2
          simp only [Option.some.injEq, Prod.mk.injEq] at hk
          have hnv := hf.hL
          obtain ⟨hjpos, ha8, hb8⟩ := hf.hw (j, a8, b8) (List.mem_of_getElem? hw)
          have hscZ : H.sc = ((H.sc.toNat : ℕ) : ℤ) := (Int.toNat_of_nonneg (by linarith [hf.hsc])).symm
          have hjZ : j = ((j.toNat : ℕ) : ℤ) := (Int.toNat_of_nonneg hjpos.le).symm
          generalize H.sc.toNat = sN at hscZ hchk hk hg2
          generalize j.toNat = jN at hjZ hchk hk hg2
          have hs2 : 2 ≤ sN := by have := hf.hsc; rw [hscZ] at this; exact_mod_cast this
          obtain ⟨hkn, htok⟩ : Nat.blt k H.n = true ∧ ms.all (tokOK p sN jN) = true := by
            simpa [Bool.and_eq_true] using hchk
          obtain ⟨hrs, hlenms⟩ := readSigned_of_readNats k ts1 ms ts2 hr
          have hkn' : k < H.n := by simpa [Nat.blt_eq] using hkn
          have htok' : ∀ u ∈ ms, tokOK p sN jN u = true := by simpa [List.all_eq_true] using htok
          have h2n := hf.h2n
          have h2nv := hf.h2nv
          have hnL : H.n ≤ p.L := by omega
          have hJ := jv_ok H p hp hnv sN hscZ hs2 hnL k hkn' bid (by rw [← hscZ]; exact hf.hB)
          have hL1 := lowList_eq H p hp H.nv hnv sN jN (by omega) ms 0 htok' (by omega) (fun hu => by omega)
          have hL2 := upList_eq H p hp H.nv hnv sN jN (by omega) ms 0 htok' (by omega) (fun hu => by omega)
          obtain ⟨hh0, hh0f, hh0s⟩ := head_pack p hp H.nv hnv a8 ha8
          obtain ⟨hh1, hh1f, hh1s⟩ := head_pack p hp H.nv hnv b8 hb8
          have hlowN : addI p.bones a8 (unitQ p 0) :: lowList H p sN (Nat.mul sN jN) ms 0
              = (ent H.nv [(0, a8)] :: lowsSem H H.nv sN jN (ms.map zz) 0).map (packQ p) := by
            rw [List.map_cons, hh0, hL1.1]
          have hupN : addI p.bones b8 (unitQ p 0) :: upList H p sN (Nat.mul sN jN) ms 0
              = (ent H.nv [(0, b8)] :: upsSem H H.nv sN jN (ms.map zz) 0).map (packQ p) := by
            rw [List.map_cons, hh1, hL2.1]
          have hlf : ∀ r ∈ ent H.nv [(0, a8)] :: lowsSem H H.nv sN jN (ms.map zz) 0,
              RowFit p r ∧ ∀ l < p.L, 4 * |cf r l| < (p.beta : ℤ) := by
            intro r hr'
            rcases List.mem_cons.1 hr' with rfl | hr'
            · exact ⟨hh0f, hh0s⟩
            · exact hL1.2 r hr'
          have huf : ∀ r ∈ ent H.nv [(0, b8)] :: upsSem H H.nv sN jN (ms.map zz) 0,
              RowFit p r ∧ ∀ l < p.L, 4 * |cf r l| < (p.beta : ℤ) := by
            intro r hr'
            rcases List.mem_cons.1 hr' with rfl | hr'
            · exact ⟨hh1f, hh1s⟩
            · exact hL2.2 r hr'
          have hjfP : Nat.add p.bones (jvP H p sN bid k).1 = packQ p (jvSem H bid k).1 := by
            apply pack_eq p hp _ hJ.fit.1
            simp only [Nat.add_eq]; push_cast; rw [hJ.lz]; ring
          have hjz := jz_eq p H.nv hnv _ _ hJ
          rw [hlowN, hupN, hjfP, hjz] at hk
          rw [hlowN, hupN] at hg2
          have hmain := pairOutV_sound p hp H.nv hnv
            (ent H.nv [(0, a8)] :: lowsSem H H.nv sN jN (ms.map zz) 0)
            (ent H.nv [(0, b8)] :: upsSem H H.nv sN jN (ms.map zz) 0) (jvSem H bid k).1
            ((jvSem H bid k).1.all (· == 0)) hlf huf hJ.fit
            (ent H.nv [(0, a8)] :: lowsSem H H.nv sN jN (ms.map zz) 0).length 0 (by omega)
            ((jvP H p sN bid k).2.1, (jvP H p sN bid k).2.2) _ hJ.tab
          simp only [List.length_map] at hk hg2
          obtain ⟨hk1, hk2⟩ := hk
          obtain ⟨hT, hF⟩ := hmain
          simp only [Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at hg2
          obtain ⟨⟨hg2m, hg2v⟩, hg2u⟩ := hg2
          let wt : Wit := Wit.mk (jvSem H bid k).2 (ent H.nv [(0, a8)] :: lowsSem H H.nv sN jN (ms.map zz) 0)
            (ent H.nv [(0, b8)] :: upsSem H H.nv sN jN (ms.map zz) 0) (jvSem H bid k).1 ((jvSem H bid k).1.all (· == 0))
          have hfs : Wit.fs H.nv wt = (jvSem H bid k).2 ++ rowsOutS H.nv
              (ent H.nv [(0, a8)] :: lowsSem H H.nv sN jN (ms.map zz) 0)
              (ent H.nv [(0, b8)] :: upsSem H H.nv sN jN (ms.map zz) 0) (jvSem H bid k).1
              ((jvSem H bid k).1.all (· == 0))
              (ent H.nv [(0, b8)] :: upsSem H H.nv sN jN (ms.map zz) 0).length
              (ent H.nv [(0, a8)] :: lowsSem H H.nv sN jN (ms.map zz) 0).length 0 := by
            unfold Wit.fs
            rw [pairsOf_eq_S]
          refine ⟨wt, ?_, ?_⟩
          · have hz1 := zip_low H H.nv sN jN hscZ j hjZ (ms.map zz) 0
            have hz2 := zip_up H H.nv sN jN hscZ j hjZ (ms.map zz) 0
            have hlen : (ms.map zz).length = k := by simpa using hlenms
            rw [hlen] at hz1 hz2
            simp only [Nat.zero_add] at hz1 hz2
            simp only [readWit, if_true]
            try dsimp only
            rw [hrs]
            try dsimp only
            rw [k0_unfold, hw]
            try dsimp only
            rw [hz1, hz2]
          · have hxs : (jvSem H bid k).2.map (rowNatQ p) ++ (rowsOutS H.nv
              (ent H.nv [(0, a8)] :: lowsSem H H.nv sN jN (ms.map zz) 0)
              (ent H.nv [(0, b8)] :: upsSem H H.nv sN jN (ms.map zz) 0) (jvSem H bid k).1
              ((jvSem H bid k).1.all (· == 0))
              (ent H.nv [(0, b8)] :: upsSem H H.nv sN jN (ms.map zz) 0).length
              (ent H.nv [(0, a8)] :: lowsSem H H.nv sN jN (ms.map zz) 0).length 0).map (rowNatQ p)
                = (Wit.fs H.nv wt).map (rowNatQ p) := by
              rw [hfs, List.map_append]
            have hfitall : ∀ r ∈ Wit.fs H.nv wt, RowFit p r := by
              intro r hr'
              rw [hfs] at hr'
              rcases List.mem_append.1 hr' with h1 | h1
              · exact hJ.vfit r h1
              · exact hF r h1
            have hnv0 : (jvP H p sN bid k).2.2 = (jvSem H bid k).2.length := by
              have := hJ.tab.len
              simpa using this
            have hTst := hT
            rw [hxs] at hTst
            have hext := ext_final p hp H.nv hnv (jvSem H bid k).2
              (ent H.nv [(0, a8)] :: lowsSem H H.nv sN jN (ms.map zz) 0)
              (ent H.nv [(0, b8)] :: upsSem H H.nv sN jN (ms.map zz) 0) (jvSem H bid k).1
              ((jvSem H bid k).1.all (· == 0)) hfitall hlf huf hJ.fit (jvP H p sN bid k).2.2 hnv0 hg2m hg2v hg2u _ hTst
            rw [extRows_eq p hp H.nv hnv _ _ _ huf hJ.fit] at hk1
            subst hk1
            subst hk2
            exact hext
        · rw [if_neg hchk] at hk; simp at hk

end Delta5.N7acc.Q

#print axioms Delta5.N7acc.Q.rdSound_readWitRD
