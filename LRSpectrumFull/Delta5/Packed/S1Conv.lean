import LRSpectrumFull.Delta5.Packed.Flt

/-!
# Packed.S1Conv: formal sums `pk`, shifts, products (soundness layer 1)
-/

namespace Delta5.Packed

theorem pk_shift (f : ℕ → ℕ) (m : ℕ) :
    ∀ n, pk f n * BB ^ m = pk (fun l => if m ≤ l then f (l - m) else 0) (n + m)
  | 0 => by
      simp only [pk, zero_mul, zero_add]
      rw [pk_congr m (g := fun _ => 0) (fun l hl => by simp [show ¬ m ≤ l by omega])]
      exact (pk_zero m).symm
  | n + 1 => by
      rw [pk, add_mul, pk_shift f m n, show n + 1 + m = (n + m) + 1 by omega, pk]
      congr 1
      simp only [show m ≤ n + m by omega, if_true, Nat.add_sub_cancel, pow_add]
      ring

theorem pk_mul_pk (a w : ℕ → ℕ) (n : ℕ) : ∀ m, pk a n * pk w m =
    pk (fun t => ∑ k ∈ Finset.range m, if k ≤ t ∧ t - k < n then a (t - k) * w k else 0) (n + m)
  | 0 => by simp [pk, pk_zero]
  | m + 1 => by
      have h1 : pk a n * pk w (m + 1) = pk a n * pk w m + w m * (pk a n * BB ^ m) := by
        rw [pk]; ring
      rw [h1, pk_mul_pk a w n m, pk_shift a m n]
      have e2 : w m * pk (fun l => if m ≤ l then a (l - m) else 0) (n + m)
          = pk (fun l => (if m ≤ l then a (l - m) else 0) * w m) (n + m) := by
        rw [mul_comm, pk_mul]
      rw [e2, pk_add]
      rw [pk_extend (f := fun t => ∑ k ∈ Finset.range (m + 1), if k ≤ t ∧ t - k < n then a (t - k) * w k else 0)
        (n := n + m) (m := n + (m + 1)) (by omega) (fun l h1 h2 => by
          have : l = n + m := by omega
          subst this
          beta_reduce
          rw [Finset.sum_range_succ]
          rw [Finset.sum_eq_zero (fun k hk => by
            have := Finset.mem_range.1 hk
            rw [if_neg (by omega)])]
          rw [if_neg (by omega)])]
      apply pk_congr
      intro l hl
      rw [Finset.sum_range_succ]
      congr 1
      by_cases h : m ≤ l
      · rw [if_pos h, if_pos ⟨h, by omega⟩]
      · rw [if_neg h, if_neg (by omega)]; simp

end Delta5.Packed
