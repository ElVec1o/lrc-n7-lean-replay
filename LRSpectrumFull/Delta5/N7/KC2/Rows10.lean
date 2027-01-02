import Mathlib
import LRSpectrumFull.Delta5.N7.KC2.Rows9

/-!
# N7.KC2.Rows10: `jvPos`/`jvZero` reductions (KC2_IMPL round 2, 2027-01-02)
-/

namespace KC2
open Delta5.N7acc Delta5.N7acc.Q Delta5.N7acc.M1

lemma lzR_le_bones (p : Q.Par) (hp : PF p) (r : List ℤ) (h : ∀ l < p.L, 4 * |cf r l| < (p.beta : ℤ)) :
    lzR p r ≤ (p.bones : ℤ) := by
  rw [bones_cast p hp]
  unfold lzR
  apply Finset.sum_le_sum
  intro l hl
  have hl' := Finset.mem_range.1 hl
  have h1 := h l hl'
  have h2 : cf r l ≤ (p.beta : ℤ) := by
    have := le_abs_self (cf r l)
    have hb : (0 : ℤ) ≤ (p.beta : ℤ) := Nat.cast_nonneg _
    linarith
  have hZ : (0 : ℤ) ≤ (ZZ p) ^ l := by unfold ZZ; positivity
  exact mul_le_mul_of_nonneg_right h2 hZ

lemma rowsStart_bad_zero (kp : KC2.Par) (K AS BS k w nA nB CUR jf VT nval bad : ℕ)
    (h : rowsStart kp K AS BS k w nA nB CUR jf VT nval bad = 0) : bad = 0 := by
  have hrs : rowsStart kp K AS BS k w nA nB CUR jf VT nval bad =
      loopRows' kp K VT AS BS (Nat.succ k) nA nB nval jf
        (Nat.mul kp.sc (fld kp.WJ w)) (Nat.add kp.c2sc1 (Nat.mul kp.sc (fld kp.WJ w))) k CUR
        (Nat.add (Nat.sub (Nat.add kp.Z (fld kp.WA w)) 64)
          (Nat.shiftLeft (Nat.sub (Nat.sub (Nat.add kp.Z (fld kp.WB w)) 64) jf) (Nat.mul kp.RS (Nat.succ k)))) bad := rfl
  rw [hrs] at h
  obtain ⟨g, hg, _⟩ := loopRows'_spec kp K VT AS BS (Nat.succ k) nA nB nval jf
    (Nat.mul kp.sc (fld kp.WJ w)) (Nat.add kp.c2sc1 (Nat.mul kp.sc (fld kp.WJ w))) k CUR
    (Nat.add (Nat.sub (Nat.add kp.Z (fld kp.WA w)) 64)
      (Nat.shiftLeft (Nat.sub (Nat.sub (Nat.add kp.Z (fld kp.WB w)) 64) jf) (Nat.mul kp.RS (Nat.succ k)))) bad
  rw [hg] at h
  obtain ⟨h1, _⟩ := loopA_zero_of _ _ _ _ _ _ _ _ _ _ _ _ h
  exact (lor_zero _ _ h1).1

end KC2
