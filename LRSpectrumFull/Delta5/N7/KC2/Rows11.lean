import Mathlib
import LRSpectrumFull.Delta5.N7.KC2.Rows10

/-!
# N7.KC2.Rows11: the `bid > 0` case of the leaf (KC2_IMPL round 2, 2027-01-02)
-/

namespace KC2
open Delta5.N7acc Delta5.N7acc.Q Delta5.N7acc.M1

lemma pos_reduce (H : Hdr) (q : Q.Par) (kp : KC2.Par) (hq : PF q) (hc : Compat kp q) (hc2 : Compat2 kp q H)
    (hf : HdrFacts H q) (k bid K' AS BS w nA nB CUR bad : ℕ) (hbid : 0 < bid) (hkn : k < H.n)
    (h : jvPos kp K' AS BS k w nA nB bid (Nat.sub kp.n1 k) CUR bad = 0) :
    bad = 0 ∧ (∀ i < H.n - 1 - k, 1 ≤ dN bid i) ∧
    ∃ JF VT nval bad1, JvOK q H.nv (JF, VT, nval) (jvSem H bid k) ∧
      rowsStart kp K' AS BS k w nA nB CUR JF VT nval bad1 = 0 := by
  have hcnt : Nat.sub kp.n1 k = H.n - 1 - k := by rw [hc2.hn1]; rfl
  rw [hcnt] at h
  have hs2 : 2 ≤ H.sc.toNat := by have := hf.hsc; omega
  have hscZ : H.sc = ((H.sc.toNat : ℕ) : ℤ) := by have := hf.hsc; omega
  have hnL : H.n ≤ q.L := by have := hf.h2nv; have := hf.hL; omega
  have hJ := jv_ok H q hq hf.hL H.sc.toNat hscZ hs2 hnL k hkn bid (by rw [← hscZ]; exact hf.hB)
  unfold jvP at hJ
  rw [if_pos hbid] at hJ
  obtain ⟨g, h1, h2⟩ := jvPos_spec kp K' AS BS k w nA nB bid (H.n - 1 - k) CUR bad
  rw [h1] at h
  have hbg := rowsStart_bad_zero _ _ _ _ _ _ _ _ _ _ _ _ _ h
  obtain ⟨hb0, hg0⟩ := lor_zero _ _ hbg
  rw [tj_sum kp q hc k bid (H.n - 1 - k)] at h
  have hjf : jfPos q bid k (H.n - 1 - k) ≤ q.bones := by
    have := hJ.lz
    have h3 := lzR_le_bones q hq _ hJ.fit.2
    have : ((jfPos q bid k (H.n - 1 - k) : ℕ) : ℤ) ≤ (q.bones : ℤ) := by
      simp only [] at this; linarith
    exact_mod_cast this
  rw [vt_sum kp q hc H.sc.toNat k bid (H.n - 1 - k) _ hc2.hsc hjf] at h
  refine ⟨hb0, ?_, _, _, _, _, hJ, h⟩
  intro i hi
  have := h2 hg0 i hi
  unfold gqP at this
  rw [dN_eq] at this
  simp only [Nat.sub_eq] at this
  omega

end KC2
