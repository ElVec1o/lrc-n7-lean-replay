import Mathlib
import LRSpectrumFull.Delta5.N7.KC2.Rows3

/-!
# N7.KC2.Rows4: digits of the witness table `WT` (KC2_IMPL round 2, 2027-01-02)
-/

namespace KC2
open Delta5.N7acc Delta5.N7acc.Q Delta5.N7acc.M1

lemma two_part_sum (X k : ℕ) (f g : ℕ → ℕ) :
    f 0 + g 0 * X ^ (k + 1) + ∑ t ∈ Finset.range k, (f (t + 1) * X ^ (t + 1) + g (t + 1) * X ^ ((k + 1) + (t + 1)))
      = ∑ i ∈ Finset.range ((k + 1) + (k + 1)), (if i < k + 1 then f i else g (i - (k + 1))) * X ^ i := by
  rw [Finset.sum_range_add]
  have h1 : ∑ i ∈ Finset.range (k + 1), (if i < k + 1 then f i else g (i - (k + 1))) * X ^ i
      = ∑ i ∈ Finset.range (k + 1), f i * X ^ i := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [if_pos (Finset.mem_range.1 hi)]
  have h2 : ∑ j ∈ Finset.range (k + 1), (if (k + 1) + j < k + 1 then f ((k + 1) + j) else g ((k + 1) + j - (k + 1))) * X ^ ((k + 1) + j)
      = ∑ j ∈ Finset.range (k + 1), g j * X ^ ((k + 1) + j) := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [if_neg (by omega)]
    congr 2
    omega
  rw [h1, h2, Finset.sum_range_succ' (fun i => f i * X ^ i), Finset.sum_range_succ' (fun j => g j * X ^ ((k + 1) + j)),
    Finset.sum_add_distrib]
  simp only [pow_zero, mul_one, add_zero]
  ring

lemma shl_X (kp : KC2.Par) (q : Q.Par) (hq : PF q) (hc : Compat kp q) (x s : ℕ) :
    Nat.shiftLeft x (Nat.mul kp.RS s) = x * q.X ^ s := by
  rw [hc.hRS]
  refine (Nat.shiftLeft_eq x _).trans ?_
  rw [X_eq_pow q hq, ← pow_mul]
  rfl

lemma X_gt_one (q : Q.Par) (hq : PF q) : 1 < q.X := by
  have h2 : 1 < 2 ^ q.W := base_gt_one q.W (by have := hq.hW; omega)
  rw [hq.hX]
  exact Nat.one_lt_pow (by omega) h2

lemma wt_build (kp : KC2.Par) (q : Q.Par) (hq : PF q) (hc : Compat kp q) (k jf jj : ℕ) (tok : ℕ → ℕ) (f g : ℕ → ℕ)
    (hlow : ∀ t < k, LtE kp jj t (tok t) = f (t + 1))
    (hup : ∀ t < k, UpE kp jf (LtE kp jj t (tok t)) t = g (t + 1))
    (x0 y0 : ℕ) (hx0 : x0 = f 0) (hy0 : y0 = g 0) (hlt : ∀ i < k + 1, f i < q.X ∧ g i < q.X) :
    (∀ i < k + 1, dgT q (Nat.add x0 (Nat.shiftLeft y0 (Nat.mul kp.RS (Nat.succ k))) + rowSum kp (k + 1) jf jj tok k) i = f i) ∧
    (∀ i < k + 1, dgT q (Nat.add x0 (Nat.shiftLeft y0 (Nat.mul kp.RS (Nat.succ k))) + rowSum kp (k + 1) jf jj tok k) (k + 1 + i) = g i) := by
  have hs : ∑ t ∈ Finset.range k, (Nat.shiftLeft (LtE kp jj t (tok t)) (Nat.mul kp.RS (Nat.succ t)) +
        Nat.shiftLeft (UpE kp jf (LtE kp jj t (tok t)) t) (Nat.mul kp.RS (Nat.add (k + 1) (Nat.succ t))))
      = ∑ t ∈ Finset.range k, (f (t + 1) * q.X ^ (t + 1) + g (t + 1) * q.X ^ ((k + 1) + (t + 1))) := by
    apply Finset.sum_congr rfl
    intro t ht
    have ht := Finset.mem_range.1 ht
    rw [shl_X kp q hq hc, shl_X kp q hq hc, hup t ht, hlow t ht]
    rfl
  have hsum : Nat.add x0 (Nat.shiftLeft y0 (Nat.mul kp.RS (Nat.succ k))) + rowSum kp (k + 1) jf jj tok k
      = ∑ i ∈ Finset.range ((k + 1) + (k + 1)), (if i < k + 1 then f i else g (i - (k + 1))) * q.X ^ i := by
    rw [← two_part_sum]
    unfold rowSum
    rw [hs, shl_X kp q hq hc, hx0, hy0]
    rfl
  have hd : ∀ l < (k + 1) + (k + 1),
      dg q.X (∑ i ∈ Finset.range ((k + 1) + (k + 1)), (if i < k + 1 then f i else g (i - (k + 1))) * q.X ^ i) l
        = (if l < k + 1 then f l else g (l - (k + 1))) :=
    dg_of_sum (X_gt_one q hq) ((k + 1) + (k + 1)) (fun i => if i < k + 1 then f i else g (i - (k + 1)))
      (by
        intro l hl
        by_cases h : l < k + 1
        · simp only [h, if_true]; exact (hlt l h).1
        · simp only [h, if_false]; exact (hlt (l - (k + 1)) (by omega)).2)
  rw [hsum]
  constructor
  · intro i hi
    have := hd i (by omega)
    rw [if_pos hi] at this
    exact this
  · intro i hi
    have := hd (k + 1 + i) (by omega)
    rw [if_neg (by omega)] at this
    have e : k + 1 + i - (k + 1) = i := by omega
    rw [e] at this
    exact this

end KC2
