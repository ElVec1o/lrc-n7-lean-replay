import Mathlib
import LRSpectrumFull.Delta5.Packed.S5B

/-!
# Packed.S5C: the row sums `sigv` as a lane function
-/

namespace Delta5.Packed

def upL (M l : ℕ) : ℕ := if l / 8 < l % 8 then ln M l else 0

/-- `Σ_{b > a} w_b M[a][b]` -/
def sigRef (M s g Kf c a : ℕ) : ℕ :=
  ∑ b ∈ Finset.range 8, (if a < b then ln M (8 * a + b) else 0) * wv s g Kf c b

theorem sigv_pk {M : ℕ} (hM : InvM M) {s g Kf c : ℕ} (hs : s + g ≤ 7) (hK : Kf < 256) (hc : c < 256) :
    sigv M s g Kf c = pk (fun l => if l % 8 = 0 then sigRef M s g Kf c (l / 8) else 0) 64 := by
  have hUp : Nat.land M UPPER = pk (upL M) 64 := by
    have := land_pk_mask (ln M) (fun l _ => ln_lt M l) (fun l => l / 8 < l % 8)
    rw [← eq_pk hM.1] at this
    rw [UPPER_pk, this]
    apply pk_congr; intro l _; rfl
  have hw : wrev s g Kf c = pk (fun k => if k < 8 then wv s g Kf c (7 - k) else 0) 8 :=
    (wrev_pk s g Kf c hs).trans (pk_extend (n := 8) (m := 64) (by omega) (fun l h1 h2 => by rw [if_neg (by omega)]))
  have hprod : Nat.mul (Nat.land M UPPER) (wrev s g Kf c) =
      pk (fun t => ∑ k ∈ Finset.range 8, if k ≤ t ∧ t - k < 64 then upL M (t - k) * (if k < 8 then wv s g Kf c (7 - k) else 0) else 0) (64 + 8) := by
    rw [hUp, hw]; exact pk_mul_pk _ _ _ _
  have hup_le : ∀ l, upL M l ≤ INF := by
    intro l; unfold upL; split_ifs
    · exact hM.2 l
    · exact Nat.zero_le _
  have hbound : ∀ t, (∑ k ∈ Finset.range 8, if k ≤ t ∧ t - k < 64 then upL M (t - k) * (if k < 8 then wv s g Kf c (7 - k) else 0) else 0) < BB := by
    intro t
    have h1 : ∀ k ∈ Finset.range 8, (if k ≤ t ∧ t - k < 64 then upL M (t - k) * (if k < 8 then wv s g Kf c (7 - k) else 0) else 0) ≤ INF * 2 ^ 16 := by
      intro k _
      by_cases h1 : k ≤ t ∧ t - k < 64
      · rw [if_pos h1]
        apply Nat.mul_le_mul (hup_le _)
        by_cases h2 : k < 8
        · rw [if_pos h2]; exact (wv_lt s g Kf c _ hs hK hc).le
        · rw [if_neg h2]; exact Nat.zero_le _
      · rw [if_neg h1]; exact Nat.zero_le _
    calc _ ≤ ∑ k ∈ Finset.range 8, INF * 2 ^ 16 := Finset.sum_le_sum h1
      _ = 8 * (INF * 2 ^ 16) := by simp
      _ < BB := by decide +kernel
  have hlt : Nat.land (Nat.shiftRight (Nat.mul (Nat.land M UPPER) (wrev s g Kf c)) 896) COL0 < BB ^ 64 := by
    refine lt_of_le_of_lt (land_le_right _ _) ?_
    rw [COL0_pk]; exact pk_lt 64 (fun _ _ => bm_lt _)
  unfold sigv
  apply pk_of_ln hlt
  intro l hl
  rw [ln_land, COL0_pk, ln_pk_of_lt (fun _ _ => bm_lt _) hl,
    show Nat.shiftRight (Nat.mul (Nat.land M UPPER) (wrev s g Kf c)) 896 = Nat.shiftRight (Nat.mul (Nat.land M UPPER) (wrev s g Kf c)) (128 * 7) from rfl,
    ln_shr, hprod, ln_pk_of_lt (fun t _ => hbound t) (by omega : l + 7 < 64 + 8)]
  by_cases h8 : l % 8 = 0
  · rw [if_pos h8, if_pos h8]
    obtain ⟨a, rfl⟩ : ∃ a, l = 8 * a := ⟨l / 8, by omega⟩
    have ha : a < 8 := by omega
    rw [land_BM _ (hbound _), show 8 * a / 8 = a by omega]
    unfold sigRef
    rw [← Finset.sum_range_reflect (fun b => (if a < b then ln M (8 * a + b) else 0) * wv s g Kf c b) 8]
    apply Finset.sum_congr rfl
    intro k hk
    have hk8 := Finset.mem_range.1 hk
    rw [if_pos ⟨by omega, by omega⟩, if_pos hk8]
    unfold upL
    rw [show 8 * a + 7 - k = 8 * a + (7 - k) by omega, show (8 * a + (7 - k)) / 8 = a by omega,
      show (8 * a + (7 - k)) % 8 = 7 - k by omega, show 8 - 1 - k = 7 - k by omega]
  · rw [if_neg h8, if_neg h8, land_def]; simp

end Delta5.Packed
