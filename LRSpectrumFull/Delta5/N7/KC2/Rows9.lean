import Mathlib
import LRSpectrumFull.Delta5.N7.KC2.Rows8

/-!
# N7.KC2.Rows9: the core of `LeafBuild` (KC2_IMPL round 2, 2027-01-02)

`build_core`: if the leaf reaches `rowsStart` with a jump form / validity table that carry the semantic `jvSem` (`JvOK`), and `rowsStart ... = 0`, then the witness of the
production reader exists and the tables `WT`, `VT` carry its rows.
-/

namespace KC2
open Delta5.N7acc Delta5.N7acc.Q Delta5.N7acc.M1

theorem build_core (H : Hdr) (U : List ℕ) (q : Q.Par) (kp : KC2.Par) (hq : PF q) (hc : Compat kp q) (hc2 : Compat2 kp q H)
    (hw : WinOK kp H) (hf : HdrFacts H q) (hun : H.unit = false)
    (K' k w nA nB bid AS CUR0 JF VT nval bad1 : ℕ)
    (hjv : JvOK q H.nv (JF, VT, nval) (jvSem H bid k))
    (hk0 : k0okB H bid k = true) (hwlt : w < kp.NW)
    (hloop : rowsStart kp K' AS (Nat.shiftRight AS (Nat.mul 16 nA)) k w nA nB CUR0 JF VT nval bad1 = 0) :
    ∃ (wt : Wit) (ts' ms : List ℕ) (WT VT' BS CUR m nval' : ℕ),
      loopA kp K' WT VT' AS BS m nA nB nval' CUR 0 = 0 ∧
      readWitV H U (0 :: bid :: k :: w :: ms) = some (wt, ts') ∧
      m = wt.lows.length ∧ wt.ups.length = m ∧ nval' = wt.val.length ∧
      (∀ i < m, dgT q WT i = rowNatQ q (wt.lows.getD i []) ∧ RowFit q (wt.lows.getD i [])) ∧
      (∀ i < m, dgT q WT (m + i) = rowNatQ q (upF H.nv (wt.ups.getD i []) wt.jf) ∧
        RowFit q (upF H.nv (wt.ups.getD i []) wt.jf)) ∧
      (∀ i < nval', dgT q VT' i = rowNatQ q (wt.val.getD i []) ∧ RowFit q (wt.val.getD i [])) := by
  obtain ⟨j, a, b, hwin, hj0, hfj, hfa, hfb⟩ := hw w hwlt
  have hL := hf.hL
  have hs2 : 2 ≤ H.sc.toNat := by have := hf.hsc; omega
  have hscz : H.sc = ((H.sc.toNat : ℕ) : ℤ) := by have := hf.hsc; omega
  have hjz : j = ((j.toNat : ℕ) : ℤ) := by omega
  have hkn : k + 1 ≤ H.n := by
    have := hk0
    unfold k0okB at this
    simp only [Bool.and_eq_true, Nat.ble_eq] at this
    exact this.1
  have hmem : (j, a, b) ∈ H.wins := List.mem_of_getElem? hwin
  obtain ⟨-, ha4, hb4⟩ := hf.hw _ hmem
  simp only [] at ha4 hb4
  -- unfold rowsStart
  have hrs : rowsStart kp K' AS (Nat.shiftRight AS (Nat.mul 16 nA)) k w nA nB CUR0 JF VT nval bad1 =
      loopRows' kp K' VT AS (Nat.shiftRight AS (Nat.mul 16 nA)) (Nat.succ k) nA nB nval JF
        (Nat.mul kp.sc (fld kp.WJ w)) (Nat.add kp.c2sc1 (Nat.mul kp.sc (fld kp.WJ w))) k CUR0
        (Nat.add (Nat.sub (Nat.add kp.Z (fld kp.WA w)) 64)
          (Nat.shiftLeft (Nat.sub (Nat.sub (Nat.add kp.Z (fld kp.WB w)) 64) JF) (Nat.mul kp.RS (Nat.succ k)))) bad1 := rfl
  rw [hrs] at hloop
  obtain ⟨g2, hLoop, hg2⟩ := loopRows'_spec kp K' VT AS (Nat.shiftRight AS (Nat.mul 16 nA)) (Nat.succ k) nA nB nval JF
    (Nat.mul kp.sc (fld kp.WJ w)) (Nat.add kp.c2sc1 (Nat.mul kp.sc (fld kp.WJ w))) k CUR0
    (Nat.add (Nat.sub (Nat.add kp.Z (fld kp.WA w)) 64)
      (Nat.shiftLeft (Nat.sub (Nat.sub (Nat.add kp.Z (fld kp.WB w)) 64) JF) (Nat.mul kp.RS (Nat.succ k)))) bad1
  rw [hLoop] at hloop
  obtain ⟨hbad, hA0⟩ := loopA_zero_of _ _ _ _ _ _ _ _ _ _ _ _ hloop
  have hg2z : g2 = 0 := (lor_zero _ _ hbad).2
  have hguard := hg2 hg2z
  -- tokens
  have htok : ∀ t < k, tokOK q H.sc.toNat j.toNat (fld CUR0 (k - 1 - t)) = true := by
    intro t ht
    have := hguard t ht
    rw [hfj] at this
    exact guard_tok H q kp hc2 hc j.toNat _ this
  -- semantic objects
  obtain ⟨tok, htokd⟩ : ∃ tok : ℕ → ℕ, tok = fun t => fld CUR0 (k - 1 - t) := ⟨_, rfl⟩
  have htok' : ∀ t < k, tokOK q H.sc.toNat j.toNat (tok t) = true := by
    intro t ht; rw [htokd]; exact htok t ht
  obtain ⟨ms, hmsd⟩ : ∃ ms : List ℕ, ms = (List.range k).map tok := ⟨_, rfl⟩
  have hms : ms.length = k := by rw [hmsd]; simp
  have hmsget : ∀ t < k, ms.getD t 0 = tok t := by
    intro t ht; rw [hmsd]; simp [List.getD_eq_getElem?_getD, ht]
  have hmsz : ∀ t < k, (ms.map zz).getD t 0 = zz (tok t) := by
    intro t ht
    rw [← hmsget t ht]
    simp [List.getD_eq_getElem?_getD, hms, ht]
  have hk0e := k0_fields H bid k w ms hms j a b j.toNat hwin hjz H.sc.toNat hscz
  obtain ⟨jfit, jfsm⟩ := hjv.fit
  have hjfz : (JF : ℤ) = lzR q (jvSem H bid k).1 := hjv.lz
  -- digits of WT
  have hlowsL : ∀ t < k, (ent H.nv [(0, a)] :: lowsSem H H.nv H.sc.toNat j.toNat (ms.map zz) 0).getD (t + 1) [] =
      lowRow H H.nv H.sc.toNat j.toNat t (zz (tok t)) := by
    intro t ht
    rw [List.getD_cons_succ, lowsSem_getD H _ _ _ _ _ _ (by simpa [hms] using ht), hmsz t ht, zero_add]
  have hupsL : ∀ t < k, (ent H.nv [(0, b)] :: upsSem H H.nv H.sc.toNat j.toNat (ms.map zz) 0).getD (t + 1) [] =
      upRow H H.nv H.sc.toNat j.toNat t (zz (tok t)) := by
    intro t ht
    rw [List.getD_cons_succ, upsSem_getD H _ _ _ _ _ _ (by simpa [hms] using ht), hmsz t ht, zero_add]
  have hlowfit : ∀ i < k + 1, RowFit q ((ent H.nv [(0, a)] :: lowsSem H H.nv H.sc.toNat j.toNat (ms.map zz) 0).getD i []) ∧
      ∀ l < q.L, 4 * |cf ((ent H.nv [(0, a)] :: lowsSem H H.nv H.sc.toNat j.toNat (ms.map zz) 0).getD i []) l| < (q.beta : ℤ) := by
    intro i hi
    rcases i with _ | t
    · have hf' : 4 * (([((0 : ℕ), a)] : List (ℕ × ℤ)).map fun e => |e.2|).sum < (q.beta : ℤ) := by simpa using ha4
      simpa using ent_fit q H.nv hL _ hf'
    · rw [hlowsL t (by omega)]
      exact lowRow_small H q H.nv hL H.sc.toNat j.toNat t (tok t) (by omega) (htok' t (by omega))
  have hupfit : ∀ i < k + 1, RowFit q ((ent H.nv [(0, b)] :: upsSem H H.nv H.sc.toNat j.toNat (ms.map zz) 0).getD i []) ∧
      ∀ l < q.L, 4 * |cf ((ent H.nv [(0, b)] :: upsSem H H.nv H.sc.toNat j.toNat (ms.map zz) 0).getD i []) l| < (q.beta : ℤ) := by
    intro i hi
    rcases i with _ | t
    · have hf' : 4 * (([((0 : ℕ), b)] : List (ℕ × ℤ)).map fun e => |e.2|).sum < (q.beta : ℤ) := by simpa using hb4
      simpa using ent_fit q H.nv hL _ hf'
    · rw [hupsL t (by omega)]
      exact upRow_small H q H.nv hL H.sc.toNat j.toNat t (tok t) (by omega) (htok' t (by omega))
  have hupF : ∀ i < k + 1, RowFit q (upF H.nv ((ent H.nv [(0, b)] :: upsSem H H.nv H.sc.toNat j.toNat (ms.map zz) 0).getD i []) (jvSem H bid k).1) := by
    intro i hi
    obtain ⟨hz1, hz2⟩ := zrow_small q hq H.nv hL
    exact rowFit_pr_of_small q H.nv hL (zrow H.nv) _ _ hz2 (hupfit i hi).2 jfsm
  -- head digits
  have hx0 : Nat.sub (Nat.add kp.Z (fld kp.WA w)) 64 = rowNatQ q (ent H.nv [(0, a)]) :=
    head_digit q hq H.nv hL a ha4 _ (head_nat q hq H.nv hL kp.Z _ hc.hZ a ha4 hfa)
  have hy0 : Nat.sub (Nat.sub (Nat.add kp.Z (fld kp.WB w)) 64) JF = rowNatQ q (upF H.nv (ent H.nv [(0, b)]) (jvSem H bid k).1) :=
    head_up_digit q hq H.nv hL b hb4 _ ⟨jfit, jfsm⟩ JF _ hjfz (head_nat q hq H.nv hL kp.Z _ hc.hZ b hb4 hfb)
  -- the loop digits
  have hB := wt_build kp q hq hc k JF (Nat.mul kp.sc (fld kp.WJ w)) tok
    (fun i => rowNatQ q ((ent H.nv [(0, a)] :: lowsSem H H.nv H.sc.toNat j.toNat (ms.map zz) 0).getD i []))
    (fun i => rowNatQ q (upF H.nv ((ent H.nv [(0, b)] :: upsSem H H.nv H.sc.toNat j.toNat (ms.map zz) 0).getD i []) (jvSem H bid k).1))
    (by
      intro t ht
      have hu := htok' t ht
      have e1 := LtE_eq H q kp hq hc hc2 hf hun j.toNat t (tok t) hs2 (by omega) hu
      have e2 := lowQ_eq H q hq H.nv hL H.sc.toNat j.toNat t (tok t) (by omega) (by have := hf.h2nv; omega)
        (fun _ => by have := hf.h2nv; omega) hu
      beta_reduce
      rw [hlowsL t ht, hc2.hsc, hfj, e1, e2, rowNatQ_eq]
      rfl)
    (by
      intro t ht
      have hu := htok' t ht
      beta_reduce
      rw [hupsL t ht, hc2.hsc, hfj]
      exact UpE_eq H q kp hq hc hc2 hf hun j.toNat t (tok t) hs2 (by omega) hu _ ⟨jfit, jfsm⟩ JF hjfz)
    _ _ hx0 hy0
    (by
      intro i hi
      exact ⟨(validRow_rowNatQ q hq _ (hlowfit i hi).1).1, (validRow_rowNatQ q hq _ (hupF i hi)).1⟩)
  obtain ⟨hBl, hBu⟩ := hB
  subst htokd
  obtain ⟨wt, hwt⟩ : ∃ wt : Wit, wt = Wit.mk (jvSem H bid k).2
      (ent H.nv [(0, a)] :: lowsSem H H.nv H.sc.toNat j.toNat (ms.map zz) 0)
      (ent H.nv [(0, b)] :: upsSem H H.nv H.sc.toNat j.toNat (ms.map zz) 0)
      (jvSem H bid k).1 ((jvSem H bid k).1.all (· == 0)) := ⟨_, rfl⟩
  have hrd : readWitV H U (0 :: bid :: k :: w :: ms) = some (wt, []) := by
    unfold readWitV
    rw [show wguard H U (0 :: bid :: k :: w :: ms) = true from hk0]
    simp only [if_true]
    unfold readWit
    simp only [if_true]
    rw [← hms, readSigned_len']
    simp only []
    rw [hms, hk0e, hwt]
  have hlowlen : wt.lows.length = k + 1 := by
    rw [hwt]; simp [lowsSem_length, hms]
  have hupslen : wt.ups.length = k + 1 := by
    rw [hwt]; simp [upsSem_length, hms]
  have hvlen := hjv.tab.len
  have hvl : (jvSem H bid k).2.length = nval := by simpa using hvlen.symm
  refine ⟨wt, [], ms, _, VT, _, _, k + 1, nval, hA0, hrd, hlowlen.symm, hupslen, by rw [hwt]; exact hvl.symm, ?_, ?_, ?_⟩
  · intro i hi
    have := hBl i hi
    rw [hwt]
    exact ⟨this, (hlowfit i hi).1⟩
  · intro i hi
    have := hBu i hi
    rw [hwt]
    exact ⟨this, hupF i hi⟩
  · intro i hi
    have hi' : i < (jvSem H bid k).2.length := by omega
    have hd := hjv.tab.dig i hi
    unfold dgT
    rw [hd, getD_map_rowNatQ q _ i hi', hwt]
    exact ⟨rfl, hjv.vfit _ (List.getD_eq_getElem _ _ hi' ▸ List.getElem_mem hi')⟩

end KC2
