import Mathlib
import LRSpectrumFull.Delta5.N7.KC2.Rows11

/-!
# N7.KC2.Rows12: the `bid = 0` case of the leaf (KC2_IMPL round 2, 2027-01-02)
-/

namespace KC2
open Delta5.N7acc Delta5.N7acc.Q Delta5.N7acc.M1

lemma zero_reduce (H : Hdr) (q : Q.Par) (kp : KC2.Par) (hq : PF q) (hc : Compat kp q) (hc2 : Compat2 kp q H)
    (hf : HdrFacts H q) (k K' AS BS w nA nB CUR bad : ℕ) (hkn : k < H.n)
    (h : jvZero kp K' AS BS k w nA nB (Nat.sub kp.n1 k) CUR bad = 0) :
    ∃ JF VT nval, JvOK q H.nv (JF, VT, nval) (jvSem H 0 k) ∧
      rowsStart kp K' AS BS k w nA nB CUR JF VT nval bad = 0 := by
  have hcnt : Nat.sub kp.n1 k = H.n - 1 - k := by rw [hc2.hn1]; rfl
  rw [hcnt] at h
  have hs2 : 2 ≤ H.sc.toNat := by have := hf.hsc; omega
  have hscZ : H.sc = ((H.sc.toNat : ℕ) : ℤ) := by have := hf.hsc; omega
  have hnL : H.n ≤ q.L := by have := hf.h2nv; have := hf.hL; omega
  have hJ := jv_ok H q hq hf.hL H.sc.toNat hscZ hs2 hnL k hkn 0 (by rw [← hscZ]; exact hf.hB)
  unfold jvP at hJ
  rw [if_neg (lt_irrefl 0)] at hJ
  have hclt : H.n - 1 - k < H.n := by omega
  have hB2 : 4 * (2 ^ (H.n - 1 - k + 1) + (H.sc.toNat : ℤ)) < (q.beta : ℤ) := by
    have h1 := hf.hB
    rw [hscZ] at h1
    have h2 : (2 : ℤ) ^ (H.n - 1 - k + 1) ≤ 2 ^ (H.n + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    have h3 : (0 : ℤ) ≤ (H.n : ℤ) := Nat.cast_nonneg _
    have h4 : (H.sc.toNat : ℤ) ≥ 0 := Nat.cast_nonneg _
    nlinarith
  have hZ := zinv_all q hq H.nv hf.hL H.sc.toNat H.n (H.n - 1 - k) hs2 hnL hclt hB2
  generalize hcn : H.n - 1 - k = cnt at h hJ hB2 hZ hclt
  refine ⟨(Q.jvZero q H.n H.sc.toNat cnt).1, (Q.jvZero q H.n H.sc.toNat cnt).2.1, (Q.jvZero q H.n H.sc.toNat cnt).2.2, hJ, ?_⟩
  rw [jvZero_eq_zLoop] at h
  rcases Nat.eq_zero_or_pos cnt with h0 | h0
  · subst h0
    have e0 : Nat.shiftLeft (Nat.mul 2 (Nat.sub 1 (Nat.sub 1 0))) (Nat.mul kp.W kp.n1) = 0 := by
      simp [Nat.shiftLeft_eq]
    have h2 : rowsStart kp K' AS BS k w nA nB CUR (Nat.shiftLeft (Nat.mul 2 (Nat.sub 1 (Nat.sub 1 0))) (Nat.mul kp.W kp.n1)) 0 (Nat.pred 0) bad = 0 := h
    rw [e0] at h2
    exact h2
  · have hb : ∀ s, 1 ≤ s → s + 1 ≤ cnt → (Q.jvZero q H.n H.sc.toNat s).1 ≤ q.bones := by
      intro s hs1 hs2'
      obtain ⟨hzi⟩ := (⟨hZ s (by omega)⟩ : Nonempty _)
      have hlz := hzi.lz
      have hbd := hzi.bnd
      have hle := lzR_le_bones q hq (zst H.nv (H.sc.toNat : ℤ) H.n s).1 (by
        intro l hl
        have := (hbd l hl).2
        have h0' := (hbd l hl).1
        rw [abs_of_nonneg h0']
        have hp : (2 : ℤ) ^ (s + 1) ≤ 2 ^ (cnt + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
        have : (H.sc.toNat : ℤ) ≥ 0 := Nat.cast_nonneg _
        linarith)
      have : ((Q.jvZero q H.n H.sc.toNat s).1 : ℤ) ≤ (q.bones : ℤ) := by rw [hlz]; exact hle
      exact_mod_cast this
    have hsp := zLoop_spec kp q hq hc H.n H.sc.toNat (by rw [hc2.hn1]) (by rw [hc2.hscm2, hc2.hsc]) K' AS BS k w nA nB cnt CUR bad hb (cnt - 1) (by omega)
    have hcn1 : cnt - (cnt - 1) = 1 := by omega
    rw [hcn1] at hsp
    have hst : Q.jvZero q H.n H.sc.toNat 1 = (Nat.mul 2 (unitQ q (rhoI H.n)), 0, 0) := by
      have := jvZero_succ q H.n H.sc.toNat 0
      simp only [jvZero_zero] at this
      simpa using this
    have hl0 : Nat.shiftLeft (Nat.mul 2 (Nat.sub 1 (Nat.sub 1 cnt))) (Nat.mul kp.W kp.n1) = (Q.jvZero q H.n H.sc.toNat 1).1 := by
      rw [hst]
      have : Nat.sub 1 (Nat.sub 1 cnt) = 1 := by simp only [Nat.sub_eq]; omega
      rw [this, hc.hW, shl_unit]
      have : kp.n1 = rhoI H.n := by rw [hc2.hn1]; unfold rhoI; rfl
      rw [this]
      dsimp only
      simp only [Nat.mul_eq]
    have hcnt1 : (Q.jvZero q H.n H.sc.toNat cnt).2.2 = Nat.pred cnt := by
      rw [jvZero_cnt q H.n H.sc.toNat cnt h0]; simp only [Nat.pred_eq_sub_one]
    rw [hl0] at h
    rw [hcnt1]
    rw [hst] at hsp h
    exact hsp.symm.trans h

end KC2
