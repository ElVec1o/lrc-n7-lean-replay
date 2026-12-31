import Mathlib
import LRSpectrumFull.Delta5.N7.WLeafRV1

/-!
# N7.WLeafRV2: `lowQ`/`upQ` = `packQ` of the semantic lower/upper rows (RDSOUND_R5)
-/

namespace Delta5.N7acc.Q
open Delta5.N7acc

/-- semantic lower row of the `t`-th transported runner with shift `m` (as in `k0`) -/
def lowRow (H : Hdr) (nv sN jN t : ℕ) (m : ℤ) : Row :=
  ent nv ([(rhoI (t + 2), (sN : ℤ) * m + 1)] ++ (if H.unit then [] else [(yvI H.n (t + 2), -(sN : ℤ) * (jN : ℤ))]))

def upRow (H : Hdr) (nv sN jN t : ℕ) (m : ℤ) : Row :=
  ent nv ([(rhoI (t + 2), (sN : ℤ) * m + (sN : ℤ) - 1)] ++ (if H.unit then [] else [(yvI H.n (t + 2), -(sN : ℤ) * (jN : ℤ))]))

/-- the per-token runtime check -/
def tokOK (p : Par) (sN jN u : ℕ) : Bool :=
  Nat.blt (Nat.mul 4 (Nat.add (Nat.add (Nat.add (Nat.mul sN (Nat.succ u)) sN) 1) (Nat.mul sN jN))) p.beta

lemma abs_negnat (sN jN : ℕ) : |-((Nat.mul sN jN : ℕ) : ℤ)| = (sN : ℤ) * jN := by
  rw [abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]; simp only [Nat.mul_eq]; push_cast; ring

lemma abs_negmul (sN jN : ℕ) : |-(sN : ℤ) * (jN : ℤ)| = (sN : ℤ) * jN := by
  rw [abs_mul, abs_neg, abs_of_nonneg (Nat.cast_nonneg sN), abs_of_nonneg (Nat.cast_nonneg jN)]

lemma abs_c1_le (sN u : ℕ) : |(sN : ℤ) * zz u + 1| ≤ (sN : ℤ) * ((u : ℤ) + 1) + 1 := by
  have h0 : |(sN : ℤ) * zz u| ≤ (sN : ℤ) * ((u : ℤ) + 1) := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    exact mul_le_mul_of_nonneg_left (abs_zz_le u) (Nat.cast_nonneg _)
  have := abs_add_le ((sN : ℤ) * zz u) 1
  rw [abs_one] at this
  linarith

lemma abs_c2_le (sN u : ℕ) (hs : 1 ≤ sN) : |(sN : ℤ) * zz u + (sN : ℤ) - 1| ≤ (sN : ℤ) * ((u : ℤ) + 1) + sN := by
  have h0 : |(sN : ℤ) * zz u| ≤ (sN : ℤ) * ((u : ℤ) + 1) := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    exact mul_le_mul_of_nonneg_left (abs_zz_le u) (Nat.cast_nonneg _)
  have h1 : |(sN : ℤ) - 1| ≤ sN := by
    rw [abs_le]; constructor <;> (have : (1 : ℤ) ≤ sN := by exact_mod_cast hs) <;> linarith
  calc |(sN : ℤ) * zz u + (sN : ℤ) - 1| = |(sN : ℤ) * zz u + ((sN : ℤ) - 1)| := by ring_nf
    _ ≤ |(sN : ℤ) * zz u| + |(sN : ℤ) - 1| := abs_add_le _ _
    _ ≤ _ := by linarith

lemma tokOK_sound (p : Par) (sN jN u : ℕ) (h : tokOK p sN jN u = true) :
    4 * (((sN : ℤ) * ((u : ℤ) + 1) + 1) + (sN : ℤ) * jN + sN) < (p.beta : ℤ) := by
  unfold tokOK at h
  simp only [Nat.blt_eq, Nat.mul_eq, Nat.add_eq, Nat.succ_eq_add_one] at h
  have : ((4 * (sN * (u + 1) + sN + 1 + sN * jN) : ℕ) : ℤ) < (p.beta : ℤ) := by exact_mod_cast h
  push_cast at this
  linarith

lemma lowQ_eq (H : Hdr) (p : Par) (hp : PF p) (nv : ℕ) (hL : p.L = nv + 1) (sN jN t u : ℕ) (hs : 1 ≤ sN)
    (hρ : t + 1 < p.L) (hy : H.unit = false → H.n + t < p.L) (hf : tokOK p sN jN u = true) :
    lowQ H p sN (Nat.mul sN jN) t u = packQ p (lowRow H nv sN jN t (zz u)) := by
  have hf' := tokOK_sound p sN jN u hf
  have h1 := abs_c1_le sN u
  have hr : rhoI (t + 2) = t + 1 := by unfold rhoI; omega
  have hjj : (0 : ℤ) ≤ (sN : ℤ) * jN := by positivity
  have hnn : 0 ≤ |(sN : ℤ) * zz u + 1| := abs_nonneg _
  rw [lowQ_unfold]
  have hv := vlow_cast p hp sN u hs (rhoI (t + 2)) (by rw [hr]; exact hρ) nv hL (by
    rw [show (sN : ℤ) * zz u + 1 = (sN : ℤ) * zz u + 1 from rfl]
    have : (sN : ℤ) ≥ 1 := by exact_mod_cast hs
    nlinarith)
  by_cases hu : H.unit = true
  · rw [if_pos hu]
    unfold lowRow
    rw [if_pos hu]
    simp only [List.append_nil]
    exact row1_pack p hp nv hL (rhoI (t + 2)) (by rw [hr]; exact hρ) _ (by
      have : (sN : ℤ) ≥ 1 := by exact_mod_cast hs
      nlinarith) _ hv
  · have hu' : H.unit = false := by simpa using hu
    rw [if_neg hu]
    unfold lowRow
    rw [if_neg hu]
    have hy' := hy hu'
    have hyv : yvI H.n (t + 2) = H.n + t := by unfold yvI; omega
    have e : (-(sN : ℤ) * (jN : ℤ)) = -((Nat.mul sN jN : ℕ) : ℤ) := by simp only [Nat.mul_eq]; push_cast; ring
    simp only [List.singleton_append]
    rw [e]
    exact row2_pack p hp nv hL (rhoI (t + 2)) (yvI H.n (t + 2)) (by rw [hr]; exact hρ) (by rw [hyv]; exact hy')
      _ (Nat.mul sN jN) (by
        have : (sN : ℤ) ≥ 1 := by exact_mod_cast hs
        rw [abs_negnat]
        nlinarith) _ hv

lemma upQ_eq (H : Hdr) (p : Par) (hp : PF p) (nv : ℕ) (hL : p.L = nv + 1) (sN jN t u : ℕ) (hs : 1 ≤ sN)
    (hρ : t + 1 < p.L) (hy : H.unit = false → H.n + t < p.L) (hf : tokOK p sN jN u = true) :
    upQ H p sN (Nat.mul sN jN) t u = packQ p (upRow H nv sN jN t (zz u)) := by
  have hf' := tokOK_sound p sN jN u hf
  have h1 := abs_c2_le sN u hs
  have hr : rhoI (t + 2) = t + 1 := by unfold rhoI; omega
  have hjj : (0 : ℤ) ≤ (sN : ℤ) * jN := by positivity
  have hnn : 0 ≤ |(sN : ℤ) * zz u + (sN : ℤ) - 1| := abs_nonneg _
  have hsz : (sN : ℤ) ≥ 1 := by exact_mod_cast hs
  rw [upQ_unfold]
  have hv := vup_cast p hp sN u hs (rhoI (t + 2)) (by rw [hr]; exact hρ) nv hL (by nlinarith)
  by_cases hu : H.unit = true
  · rw [if_pos hu]
    unfold upRow
    rw [if_pos hu]
    simp only [List.append_nil]
    exact row1_pack p hp nv hL (rhoI (t + 2)) (by rw [hr]; exact hρ) _ (by nlinarith) _ hv
  · have hu' : H.unit = false := by simpa using hu
    rw [if_neg hu]
    unfold upRow
    rw [if_neg hu]
    have hy' := hy hu'
    have hyv : yvI H.n (t + 2) = H.n + t := by unfold yvI; omega
    have e : (-(sN : ℤ) * (jN : ℤ)) = -((Nat.mul sN jN : ℕ) : ℤ) := by simp only [Nat.mul_eq]; push_cast; ring
    simp only [List.singleton_append]
    rw [e]
    exact row2_pack p hp nv hL (rhoI (t + 2)) (yvI H.n (t + 2)) (by rw [hr]; exact hρ) (by rw [hyv]; exact hy')
      _ (Nat.mul sN jN) (by
        rw [abs_negnat]
        nlinarith) _ hv

/-- smallness of the semantic rows (for the pair rows): `4 |coefficient| < beta` -/
lemma lowRow_small (H : Hdr) (p : Par) (nv : ℕ) (hL : p.L = nv + 1) (sN jN t u : ℕ) (hs : 1 ≤ sN)
    (hf : tokOK p sN jN u = true) :
    RowFit p (lowRow H nv sN jN t (zz u)) ∧ ∀ l < p.L, 4 * |cf (lowRow H nv sN jN t (zz u)) l| < (p.beta : ℤ) := by
  have hf' := tokOK_sound p sN jN u hf
  have h1 := abs_c1_le sN u
  have hsz : (sN : ℤ) ≥ 1 := by exact_mod_cast hs
  have hjj : (0 : ℤ) ≤ (sN : ℤ) * jN := by positivity
  unfold lowRow
  apply ent_fit p nv hL
  split_ifs
  · simp only [List.append_nil, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]; nlinarith [abs_nonneg ((sN : ℤ) * zz u + 1)]
  · simp only [List.singleton_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [abs_negmul]
    nlinarith [abs_nonneg ((sN : ℤ) * zz u + 1)]

lemma upRow_small (H : Hdr) (p : Par) (nv : ℕ) (hL : p.L = nv + 1) (sN jN t u : ℕ) (hs : 1 ≤ sN)
    (hf : tokOK p sN jN u = true) :
    RowFit p (upRow H nv sN jN t (zz u)) ∧ ∀ l < p.L, 4 * |cf (upRow H nv sN jN t (zz u)) l| < (p.beta : ℤ) := by
  have hf' := tokOK_sound p sN jN u hf
  have h1 := abs_c2_le sN u hs
  have hsz : (sN : ℤ) ≥ 1 := by exact_mod_cast hs
  have hjj : (0 : ℤ) ≤ (sN : ℤ) * jN := by positivity
  unfold upRow
  apply ent_fit p nv hL
  split_ifs
  · simp only [List.append_nil, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]; nlinarith [abs_nonneg ((sN : ℤ) * zz u + sN - 1)]
  · simp only [List.singleton_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [abs_negmul]
    nlinarith [abs_nonneg ((sN : ℤ) * zz u + sN - 1)]

end Delta5.N7acc.Q

#print axioms Delta5.N7acc.Q.lowQ_eq
#print axioms Delta5.N7acc.Q.upQ_eq
#print axioms Delta5.N7acc.Q.lowRow_small
#print axioms Delta5.N7acc.Q.upRow_small
