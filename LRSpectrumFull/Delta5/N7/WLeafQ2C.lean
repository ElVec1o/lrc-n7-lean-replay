import Mathlib
import LRSpectrumFull.Delta5.N7.WLeafQ2B

/-!
# N7.WLeafQ2C: lane sums of the pair loop (LEAN_WLEAFQ2, 2026-12-26)
-/

namespace Delta5.N7acc.Q
open Delta5.N7acc

lemma shr_eq (a b : ℕ) : Nat.shiftRight a b = a / 2 ^ b := Nat.shiftRight_eq_div_pow a b

lemma shr_mod_eq_dgT (p : Par) (hp : PF p) (T i : ℕ) :
    Nat.mod (Nat.shiftRight T (Nat.mul i p.RS)) p.X = dgT p T i := by
  unfold dgT dg
  rw [shr_eq]
  show T / 2 ^ (i * p.RS) % p.X = T / p.X ^ i % p.X
  congr 2
  rw [hp.hX, hp.hRS, ← pow_mul, ← pow_mul]
  congr 1; ring

lemma IM_pos (p : Par) (hp : PF p) : 0 < p.IM := by rw [hp.hIM]; positivity

lemma prs_mem (p : Par) (hp : PF p) : ∀ (n F : ℕ), ∀ r ∈ prs p n F, r.1 < p.IM ∧ r.2 < 2 ^ p.MB := by
  intro n
  induction n with
  | zero => intro F r hr; simp [prs] at hr
  | succ n ih =>
    intro F r hr
    simp only [prs, List.mem_cons] at hr
    rcases hr with rfl | hr
    · refine ⟨?_, ?_⟩
      · exact Nat.mod_lt _ (IM_pos p hp)
      · show (F.mod p.PM).shiftRight p.IB < 2 ^ p.MB
        rw [shr_eq]
        show (F % p.PM) / 2 ^ p.IB < 2 ^ p.MB
        rw [Nat.div_lt_iff_lt_mul (by positivity)]
        calc F % p.PM < p.PM := Nat.mod_lt _ (by rw [hp.hPM]; positivity)
          _ = 2 ^ p.MB * 2 ^ p.IB := by rw [hp.hPM, ← pow_add, add_comm]
    · exact ih _ r hr

lemma length_prs (p : Par) : ∀ (n F : ℕ), (prs p n F).length = n := by
  intro n
  induction n with
  | zero => intro F; simp [prs]
  | succ n ih => intro F; simp [prs, ih]

/-- lane `l` of the sum of `m_k * row_k` -/
def laneSum (p : Par) (T : ℕ) (ps : List (ℕ × ℕ)) (l : ℕ) : ℕ :=
  (ps.map fun r => r.2 * dg (2 ^ p.W) (dgT p T r.1) l).sum

lemma q_expand (p : Par) (hp : PF p) (T : ℕ) : ∀ ps : List (ℕ × ℕ),
    (ps.map fun r => r.2 * dgT p T r.1).sum = ∑ l ∈ Finset.range (p.L + 1), laneSum p T ps l * (2 ^ p.W) ^ l := by
  have hb : 1 < 2 ^ p.W := by
    have : 2 ^ 1 ≤ 2 ^ p.W := Nat.pow_le_pow_right (by norm_num) (by have := hp.hW; omega)
    omega
  intro ps
  induction ps with
  | nil => simp [laneSum]
  | cons r rs ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ih]
    have hlt : dgT p T r.1 < (2 ^ p.W) ^ (p.L + 1) := by
      rw [← hp.hX]; exact dg_lt (by rw [hp.hX]; positivity) _ _
    have hs := sum_dg hb (p.L + 1) _ hlt
    have e1 : r.2 * dgT p T r.1 = ∑ l ∈ Finset.range (p.L + 1), (r.2 * dg (2 ^ p.W) (dgT p T r.1) l) * (2 ^ p.W) ^ l := by
      conv_lhs => rw [hs]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro l _; ring
    rw [e1, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro l _
    simp only [laneSum, List.map_cons, List.sum_cons]
    ring

/-- digit bound of a valid table slot, lanes `0..L` -/
lemma dig_lt (p : Par) (hp : PF p) (T : ℕ) (hT : ValidT p T) (i l : ℕ) (hl : l ≤ p.L) :
    dg (2 ^ p.W) (dgT p T i) l < 2 ^ (p.BE + 1) := by
  rcases hT i with h0 | ⟨h1, h2⟩
  · rw [h0]; simp [dg]
  · rcases Nat.lt_or_ge l p.L with h | h
    · exact h2 l h
    · have : l = p.L := by omega
      subst this
      rw [h1]
      calc 1 < 2 := by norm_num
        _ = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (p.BE + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)

lemma laneSum_lt (p : Par) (hp : PF p) (T : ℕ) (hT : ValidT p T) (ps : List (ℕ × ℕ)) (hm : ∀ r ∈ ps, r.2 < 2 ^ p.MB)
    (hlen : ps.length < 256) (l : ℕ) (hl : l ≤ p.L) : laneSum p T ps l < 2 ^ (p.MB + p.BE + 9) := by
  unfold laneSum
  have h1 : ∀ t ∈ ps.map (fun r => r.2 * dg (2 ^ p.W) (dgT p T r.1) l), t ≤ 2 ^ (p.MB + p.BE + 1) := by
    intro t ht
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 ht
    have a1 := hm r hr
    have a2 := dig_lt p hp T hT r.1 l hl
    calc r.2 * dg (2 ^ p.W) (dgT p T r.1) l ≤ 2 ^ p.MB * 2 ^ (p.BE + 1) :=
          Nat.mul_le_mul (le_of_lt a1) (le_of_lt a2)
      _ = 2 ^ (p.MB + p.BE + 1) := by rw [← pow_add]; congr 1 <;> omega
  have h2 := List.sum_le_card_nsmul _ _ h1
  rw [List.length_map, smul_eq_mul] at h2
  calc _ ≤ ps.length * 2 ^ (p.MB + p.BE + 1) := h2
    _ < 2 ^ 8 * 2 ^ (p.MB + p.BE + 1) := by
        apply Nat.mul_lt_mul_of_pos_right (by simpa using hlen) (by positivity)
    _ = 2 ^ (p.MB + p.BE + 9) := by rw [← pow_add]; congr 1 <;> omega

end Delta5.N7acc.Q
