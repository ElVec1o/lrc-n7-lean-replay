import Mathlib
import LRSpectrumFull.Delta5.N7.KC2.Rows12
import LRSpectrumFull.Delta5.N7.KC2.LeafFinal

/-!
# N7.KC2.Rows13: `LeafBuild` for a general header and parameter (KC2_IMPL round 2, 2027-01-02)
-/

namespace KC2
open Delta5.N7acc Delta5.N7acc.Q Delta5.N7acc.M1

lemma zLoop_bad_zero (kp : KC2.Par) (K AS BS k w nA nB cnt CUR bad : ℕ) :
    ∀ r l VT, zLoop kp K AS BS k w nA nB cnt CUR bad r l VT = 0 → bad = 0 := by
  intro r
  induction r with
  | zero => intro l VT h; exact rowsStart_bad_zero _ _ _ _ _ _ _ _ _ _ _ _ _ h
  | succ r ih => intro l VT h; exact ih _ _ h

theorem leafBuild_gen (H : Hdr) (U : List ℕ) (q : Q.Par) (kp : KC2.Par) (hq : PF q) (hc : Compat kp q)
    (hc2 : Compat2 kp q H) (hw : WinOK kp H) (hf : HdrFacts H q) (hun : H.unit = false) :
    LeafBuild H U kp q := by
  intro K' k w nA nB bid AS hgo
  have hbad : ∀ (b : ℕ), b = Nat.lor (Nat.sub (Nat.succ k) kp.n) (Nat.sub (Nat.succ w) kp.NW) → b = 0 →
      k < H.n ∧ w < kp.NW := by
    intro b hb h0
    rw [h0] at hb
    obtain ⟨h1, h2⟩ := lor_zero _ _ hb.symm
    simp only [Nat.sub_eq] at h1 h2
    have := hc2.hn
    omega
  by_cases hb0 : bid = 0
  · subst hb0
    have hgo' : jvZero kp K' AS (Nat.shiftRight AS (Nat.mul 16 nA)) k w nA nB (Nat.sub kp.n1 k)
        (Nat.shiftRight (Nat.shiftRight AS (Nat.mul 16 nA)) (Nat.mul 16 nB))
        (Nat.lor (Nat.sub (Nat.succ k) kp.n) (Nat.sub (Nat.succ w) kp.NW)) = 0 := hgo
    rw [jvZero_eq_zLoop] at hgo'
    have hb := zLoop_bad_zero _ _ _ _ _ _ _ _ _ _ _ _ _ _ hgo'
    obtain ⟨hkn, hwlt⟩ := hbad _ rfl hb
    rw [← jvZero_eq_zLoop] at hgo'
    obtain ⟨JF, VT, nval, hjv, hrs⟩ := zero_reduce H q kp hq hc hc2 hf k K' AS _ w nA nB _ _ hkn hgo'
    have hk0 : k0okB H 0 k = true := by
      unfold k0okB
      simp only [Bool.and_eq_true, Nat.ble_eq, Bool.or_eq_true, Nat.beq_eq, true_or, and_true]
      omega
    exact build_core H U q kp hq hc hc2 hw hf hun K' k w nA nB 0 AS _ JF VT nval _ hjv hk0 hwlt hrs
  · have hbid : 0 < bid := Nat.pos_of_ne_zero hb0
    have hbeq : Nat.beq bid 0 = false := by
      cases h : Nat.beq bid 0 with
      | false => rfl
      | true => exact absurd (Nat.eq_of_beq_eq_true h) hb0
    have hgo' : jvPos kp K' AS (Nat.shiftRight AS (Nat.mul 16 nA)) k w nA nB bid (Nat.sub kp.n1 k)
        (Nat.shiftRight (Nat.shiftRight AS (Nat.mul 16 nA)) (Nat.mul 16 nB))
        (Nat.lor (Nat.sub (Nat.succ k) kp.n) (Nat.sub (Nat.succ w) kp.NW)) = 0 := by
      unfold leafGo at hgo
      rw [hbeq] at hgo
      exact hgo
    have hcnt : Nat.sub kp.n1 k = H.n - 1 - k := by rw [hc2.hn1]; rfl
    obtain ⟨g, h1, _⟩ := jvPos_spec kp K' AS (Nat.shiftRight AS (Nat.mul 16 nA)) k w nA nB bid (Nat.sub kp.n1 k)
      (Nat.shiftRight (Nat.shiftRight AS (Nat.mul 16 nA)) (Nat.mul 16 nB))
      (Nat.lor (Nat.sub (Nat.succ k) kp.n) (Nat.sub (Nat.succ w) kp.NW))
    have hbg := rowsStart_bad_zero _ _ _ _ _ _ _ _ _ _ _ _ _ (h1 ▸ hgo')
    obtain ⟨hb, _⟩ := lor_zero _ _ hbg
    obtain ⟨hkn, hwlt⟩ := hbad _ rfl hb
    obtain ⟨-, hdig, JF, VT, nval, bad1, hjv, hrs⟩ := pos_reduce H q kp hq hc hc2 hf k bid K' AS _ w nA nB _ _ hbid hkn hgo'
    have hk0 : k0okB H bid k = true := by
      unfold k0okB
      simp only [Bool.and_eq_true, Nat.ble_eq, Bool.or_eq_true, Nat.beq_eq, List.all_eq_true, List.mem_range,
        Bool.not_eq_true']
      refine ⟨by omega, Or.inr ?_⟩
      intro i hi
      have := hdig i hi
      unfold dN at this
      cases h : Nat.beq ((bid / 4 ^ i) % 4) 0
      · rfl
      · have h2 := Nat.eq_of_beq_eq_true h
        omega
    exact build_core H U q kp hq hc hc2 hw hf hun K' k w nA nB bid AS _ JF VT nval bad1 hjv hk0 hwlt hrs

end KC2
