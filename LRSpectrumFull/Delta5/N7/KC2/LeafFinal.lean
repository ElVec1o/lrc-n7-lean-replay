import Mathlib
import LRSpectrumFull.Delta5.N7.KC2.LeafChain

/-!
# N7.KC2.LeafFinal: `LeafSound` from the single remaining obligation `LeafBuild` (KC2_IMPL, 2027-01-02)

`LeafBuild` is the statement that the row-building part of the KC2 leaf (`jvPos`/`jvZero`/`rowsStart`/`loopRows`) produces, when the leaf check passes, tables `WT`, `VT`
that carry exactly the rows of the witness `wt` that the production reader `readWitV` would return for the token list `0 :: bid :: k :: w :: ms`.
It is NOT proved here (it is the 18-28 h item of the plan).  Everything else about the leaf is proved: `idChain_sound` (loops), the zero-row push,
the pair facets and the assembly below.  The theorem `chunk_closedKC_of_build` is therefore UNCONDITIONAL modulo `LeafBuild H U kp p`.
-/

namespace KC2
open Delta5.N7acc Delta5.N7acc.Q Delta5.N7acc.M1

lemma kok_zero_push (p : Q.Par) (hp : PF p) (T K : ℕ) (hK : KOK p T K) : KOK p T (cutRow p K (p.bones + p.XL)) := by
  have hz := validRow_zero p hp
  refine ⟨validT_cut p hp K _ hK.1 hz, fun x hx hc => ?_⟩
  exact (cellT_cut p hp K _ hz x).2 ⟨hK.2 x hx hc, le_of_eq (eval_zero_row p hp x).symm⟩

/-- THE REMAINING OBLIGATION (LEAF-B): the rows built by the KC2 leaf are the rows of the witness of the production reader -/
def LeafBuild (H : Hdr) (U : List ℕ) (kp : KC2.Par) (p : Q.Par) : Prop :=
  ∀ (K' k w nA nB bid AS : ℕ), leafGo kp K' k w nA nB bid AS = 0 →
    ∃ (wt : Wit) (ts' ms : List ℕ) (WT VT BS CUR m nval : ℕ),
      loopA kp K' WT VT AS BS m nA nB nval CUR 0 = 0 ∧
      readWitV H U (0 :: bid :: k :: w :: ms) = some (wt, ts') ∧
      m = wt.lows.length ∧ wt.ups.length = m ∧ nval = wt.val.length ∧
      (∀ i < m, dgT p WT i = rowNatQ p (wt.lows.getD i []) ∧ RowFit p (wt.lows.getD i [])) ∧
      (∀ i < m, dgT p WT (m + i) = rowNatQ p (upF H.nv (wt.ups.getD i []) wt.jf) ∧
        RowFit p (upF H.nv (wt.ups.getD i []) wt.jf)) ∧
      (∀ i < nval, dgT p VT i = rowNatQ p (wt.val.getD i []) ∧ RowFit p (wt.val.getD i []))

theorem leafSound_of_build (H : Hdr) (U : List ℕ) (kp : KC2.Par) (p : Q.Par) (hp : PF p) (hc : Compat kp p)
    (hz2 : kp.Z2 = 2 * (p.bones + p.XL)) (hL : p.L = H.nv + 1) (hb : LeafBuild H U kp p) : LeafSound H U kp p := by
  intro T K S hT hK h
  have hK' : KOK p T (cutRow p K (p.bones + p.XL)) := kok_zero_push p hp T K hK
  have hgo : leafGo kp (Nat.add (Nat.shiftLeft K kp.RS) kp.Z) (Nat.mod S 65536)
      (Nat.mod (Nat.shiftRight S (Nat.mul 16 1)) 65536) (Nat.mod (Nat.shiftRight S (Nat.mul 16 2)) 65536)
      (Nat.mod (Nat.shiftRight S (Nat.mul 16 3)) 65536) (Nat.mod (Nat.shiftRight S (Nat.mul 16 4)) 65536)
      (Nat.shiftRight S 80) = 0 := h
  have hKe : Nat.add (Nat.shiftLeft K kp.RS) kp.Z = cutRow p K (p.bones + p.XL) := by
    unfold cutRow; rw [hc.hRS, hc.hZ]
  rw [hKe] at hgo
  obtain ⟨wt, ts', ms, WT, VT, BS, CUR, m, nval, hloop, hrd, hm, hmu, hv, hLr, hUr, hVr⟩ := hb _ _ _ _ _ _ _ hgo
  have hnv : p.L - 1 = H.nv := by omega
  intro x hx hcell
  obtain ⟨hdom, hval⟩ := idChain_sound p hp kp hc hz2 T _ hK' WT VT _ BS m _ _ nval CUR
    (fun i => wt.lows.getD i []) (fun i => upF H.nv (wt.ups.getD i []) wt.jf) (fun i => wt.val.getD i [])
    hLr hUr hVr hloop x hx hcell
  rw [hnv] at hdom hval
  refine Or.inl ⟨wt.fs H.nv, ⟨_, wt, ts', hrd, rfl⟩, ?_⟩
  intro f hf
  rw [hnv]
  have hfs : wt.fs H.nv = wt.val ++ pairsOf H.nv wt := rfl
  rcases List.mem_append.1 (hfs ▸ hf) with hfv | hfp
  · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hfv
    have := hval j (by omega)
    rwa [List.getD_eq_getElem _ _ hj] at this
  · obtain ⟨ia, hia, ib, hib, rfl⟩ := mem_pairsOf_idx H.nv wt f hfp
    have hib' : ib < m := by omega
    rw [eval_upF]
    have := hdom ia (by omega) ib hib'
    linarith

/-- THE KC2 CHUNK THEOREM, modulo `LeafBuild` only -/
theorem chunk_closedKC_of_build (H : Hdr) (hH : HdrOK H) (U : List ℕ) (hC : CascOKOn H U) (p : Q.Par) (hp : PF p)
    (hL : p.L = H.nv + 1) (hpar : parOK p = true) (kp : KC2.Par) (hc : Compat kp p)
    (hz2 : kp.Z2 = 2 * (p.bones + p.XL)) (hb : LeafBuild H U kp p)
    (toks : List ℕ) (T0 n0 : ℕ) (hs : List ℕ)
    (h : runChunkKC kp toks T0 n0 hs = true)
    (hch : ∀ T ∈ hs, Good p (GoalW H) T) : Good p (GoalW H) T0 :=
  chunk_closedKC H hH U hC p hp hL hpar kp hc (leafSound_of_build H U kp p hp hc hz2 hL hb) toks T0 n0 hs h hch

end KC2

#print axioms KC2.leafSound_of_build
#print axioms KC2.chunk_closedKC_of_build
