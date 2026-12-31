import Mathlib
import LRSpectrumFull.Delta5.N7.WLeafRV9

/-!
# N7.WLeafRV10: `RdSound H p (readWitRV H p)` under `hdrOKV` (RDSOUND_R5)
-/

namespace Delta5.N7acc.Q
open Delta5.N7acc

theorem rdSound_readWitRV (H : Hdr) (p : Par) (hp : PF p) (hH : hdrOKV H p = true) : RdSound H p (readWitRV H p) := by
  have hf := hdrOKV_facts H p hH
  intro ts FT nfs ts' h
  rcases ts with _ | ⟨kind, ts0⟩
  · simp [readWitRV] at h
  simp only [readWitRV] at h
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
    cases hk : k0V H p bid k w ms with
    | none => rw [hk] at h; simp at h
    | some r2 =>
      obtain ⟨FT0, nf0⟩ := r2
      rw [hk] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      unfold k0V at hk
      cases hw : H.wins[w]? with
      | none => rw [hw] at hk; simp at hk
      | some wv =>
        obtain ⟨j, a8, b8⟩ := wv
        rw [hw] at hk
        simp only [] at hk
        by_cases hchk : (Nat.blt k H.n && ms.all (tokOK p H.sc.toNat j.toNat)) = true
        · rw [if_pos hchk] at hk
          simp only [Option.some.injEq, Prod.mk.injEq] at hk
          have hnv := hf.hL
          obtain ⟨hjpos, ha8, hb8⟩ := hf.hw (j, a8, b8) (List.mem_of_getElem? hw)
          have hscZ : H.sc = ((H.sc.toNat : ℕ) : ℤ) := (Int.toNat_of_nonneg (by linarith [hf.hsc])).symm
          have hjZ : j = ((j.toNat : ℕ) : ℤ) := (Int.toNat_of_nonneg hjpos.le).symm
          generalize H.sc.toNat = sN at hscZ hchk hk
          generalize j.toNat = jN at hjZ hchk hk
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
          have hmain := pairOutV_sound p hp H.nv hnv
            (ent H.nv [(0, a8)] :: lowsSem H H.nv sN jN (ms.map zz) 0)
            (ent H.nv [(0, b8)] :: upsSem H H.nv sN jN (ms.map zz) 0) (jvSem H bid k).1
            ((jvSem H bid k).1.all (· == 0)) hlf huf hJ.fit
            (ent H.nv [(0, a8)] :: lowsSem H H.nv sN jN (ms.map zz) 0).length 0 (by omega)
            ((jvP H p sN bid k).2.1, (jvP H p sN bid k).2.2) _ hJ.tab
          simp only [List.length_map] at hk
          rw [hk] at hmain
          obtain ⟨hT, hF⟩ := hmain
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
            refine ⟨?_, ?_, ?_⟩
            · have := hT.len
              simp only [] at this
              rw [this, hxs]; simp
            · intro r hr'
              rw [hfs] at hr'
              rcases List.mem_append.1 hr' with h1 | h1
              · exact hJ.vfit r h1
              · exact hF r h1
            · intro i hi
              have hd := hT.dig i hi
              simp only [] at hd
              rw [hd, hxs]
              have hlen' : nf0 = (Wit.fs H.nv wt).length := by
                have := hT.len; simp only [] at this
                rw [this, hxs]; simp
              have hlen : i < (Wit.fs H.nv wt).length := by omega
              rw [List.getD_eq_getElem _ _ (by simpa using hlen), List.getD_eq_getElem _ _ hlen]
              simp
        · rw [if_neg hchk] at hk; simp at hk

end Delta5.N7acc.Q

#print axioms Delta5.N7acc.Q.rdSound_readWitRV
