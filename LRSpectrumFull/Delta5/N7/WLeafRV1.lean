import Mathlib
import LRSpectrumFull.Delta5.N7.WLeafRV0

/-!
# N7.WLeafRV1: the packed lower/upper forms `lowQ`/`upQ` equal `packQ` of the semantic rows (RDSOUND_R5)
-/

namespace Delta5.N7acc.Q
open Delta5.N7acc

lemma ent_nonneg (p : Par) (hp : PF p) (nv : ℕ) (hL : p.L = nv + 1) (es : List (ℕ × ℤ)) (h : ∀ e ∈ es, e.1 < p.L)
    (hf : 4 * (es.map fun e => |e.2|).sum < (p.beta : ℤ)) :
    0 ≤ (p.bones : ℤ) + (es.map fun e => e.2 * (ZZ p) ^ e.1).sum := by
  have h1 := packQ_lz p hp (ent nv es) (ent_fit p nv hL es hf).1
  rw [ent_lz p nv hL es h] at h1
  have h2 : (0 : ℤ) ≤ ((packQ p (ent nv es) : ℕ) : ℤ) := Nat.cast_nonneg _
  linarith

/-- the second entry: subtract `jj` units at lane `y` -/
lemma row2_pack (p : Par) (hp : PF p) (nv : ℕ) (hL : p.L = nv + 1) (ρ y : ℕ) (hρ : ρ < p.L) (hy : y < p.L)
    (c1 : ℤ) (jj : ℕ) (hf : 4 * (|c1| + |-(jj : ℤ)|) < (p.beta : ℤ)) (v : ℕ)
    (hv : (v : ℤ) = (p.bones : ℤ) + c1 * (ZZ p) ^ ρ) :
    Nat.sub v (Nat.mul jj (unitQ p y)) = packQ p (ent nv [(ρ, c1), (y, -(jj : ℤ))]) := by
  have hb : ∀ e ∈ [(ρ, c1), (y, -(jj : ℤ))], e.1 < p.L := by
    intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> assumption
  have hf' : 4 * (([(ρ, c1), (y, -(jj : ℤ))] : List (ℕ × ℤ)).map fun e => |e.2|).sum < (p.beta : ℤ) := by
    simpa using hf
  have hnn := ent_nonneg p hp nv hL _ hb hf'
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hnn
  apply ent_pack p hp nv hL _ hb hf'
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  have hu := unitQ_cast p y
  have e1 : (Nat.sub v (Nat.mul jj (unitQ p y)) : ℕ) = v - jj * unitQ p y := rfl
  rw [e1]
  have hle : jj * unitQ p y ≤ v := by
    have : ((jj * unitQ p y : ℕ) : ℤ) ≤ (v : ℤ) := by
      push_cast; rw [hu, hv]; linarith
    exact_mod_cast this
  rw [Nat.cast_sub hle]
  push_cast
  rw [hu, hv]; ring

lemma row1_pack (p : Par) (hp : PF p) (nv : ℕ) (hL : p.L = nv + 1) (ρ : ℕ) (hρ : ρ < p.L)
    (c1 : ℤ) (hf : 4 * |c1| < (p.beta : ℤ)) (v : ℕ)
    (hv : (v : ℤ) = (p.bones : ℤ) + c1 * (ZZ p) ^ ρ) :
    v = packQ p (ent nv [(ρ, c1)]) := by
  have hb : ∀ e ∈ [(ρ, c1)], e.1 < p.L := by
    intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl; assumption
  apply ent_pack p hp nv hL _ hb (by simpa using hf)
  simpa using hv

/-- cast of `bones - (b) * unit` etc.: the single-lane value -/
lemma lane_val (p : Par) (hp : PF p) (nv : ℕ) (hL : p.L = nv + 1) (ρ : ℕ) (hρ : ρ < p.L) (c : ℤ)
    (hf : 4 * |c| < (p.beta : ℤ)) : 0 ≤ (p.bones : ℤ) + c * (ZZ p) ^ ρ := by
  have := ent_nonneg p hp nv hL [(ρ, c)] (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl; assumption) (by simpa using hf)
  simpa using this

def vlow (p : Par) (sc u rho : ℕ) : ℕ :=
  if Nat.beq (Nat.mod u 2) 1 then Nat.sub p.bones (Nat.mul (Nat.sub (Nat.mul sc (Nat.shiftRight (Nat.succ u) 1)) 1) rho)
  else Nat.add p.bones (Nat.mul (Nat.succ (Nat.mul sc (Nat.shiftRight (Nat.succ u) 1))) rho)

def vup (p : Par) (sc u rho : ℕ) : ℕ :=
  if Nat.beq (Nat.mod u 2) 1 then Nat.sub p.bones (Nat.mul (Nat.succ (Nat.mul sc (Nat.sub (Nat.shiftRight (Nat.succ u) 1) 1))) rho)
  else Nat.add p.bones (Nat.mul (Nat.sub (Nat.add (Nat.mul sc (Nat.shiftRight (Nat.succ u) 1)) sc) 1) rho)

lemma lowQ_unfold (H : Hdr) (p : Par) (sc jj t u : ℕ) :
    lowQ H p sc jj t u = if H.unit = true then vlow p sc u (unitQ p (rhoI (t + 2)))
      else Nat.sub (vlow p sc u (unitQ p (rhoI (t + 2)))) (Nat.mul jj (unitQ p (yvI H.n (t + 2)))) := rfl

lemma upQ_unfold (H : Hdr) (p : Par) (sc jj t u : ℕ) :
    upQ H p sc jj t u = if H.unit = true then vup p sc u (unitQ p (rhoI (t + 2)))
      else Nat.sub (vup p sc u (unitQ p (rhoI (t + 2)))) (Nat.mul jj (unitQ p (yvI H.n (t + 2)))) := rfl

lemma zz_eq (u : ℕ) : zz u = if u % 2 = 0 then ((u / 2 : ℕ) : ℤ) else -(((u + 1) / 2 : ℕ) : ℤ) := rfl

lemma abs_zz_le (u : ℕ) : |zz u| ≤ (u : ℤ) + 1 := by
  rw [zz_eq]
  split_ifs with h
  · rw [abs_of_nonneg (by positivity)]
    have : u / 2 ≤ u := Nat.div_le_self _ _
    have : ((u / 2 : ℕ) : ℤ) ≤ u := by exact_mod_cast this
    linarith
  · rw [abs_neg, abs_of_nonneg (by positivity)]
    have : (u + 1) / 2 ≤ u + 1 := Nat.div_le_self _ _
    have : (((u + 1) / 2 : ℕ) : ℤ) ≤ (u : ℤ) + 1 := by exact_mod_cast this
    linarith

/-- value of the first form: lower -/
lemma vlow_cast (p : Par) (hp : PF p) (sN u : ℕ) (hs : 1 ≤ sN) (ρ : ℕ) (hρ : ρ < p.L) (nv : ℕ) (hL : p.L = nv + 1)
    (hf : 4 * (|(sN : ℤ) * zz u + 1|) < (p.beta : ℤ)) :
    ((vlow p sN u (unitQ p ρ) : ℕ) : ℤ) = (p.bones : ℤ) + ((sN : ℤ) * zz u + 1) * (ZZ p) ^ ρ := by
  have hu := unitQ_cast p ρ
  unfold vlow
  rw [shr_eq]
  simp only [Nat.succ_eq_add_one, pow_one]
  rcases Nat.mod_two_eq_zero_or_one u with h | h
  · have hb : Nat.beq (Nat.mod u 2) 1 = false := by
      show Nat.beq (u % 2) 1 = false; rw [h]; rfl
    rw [if_neg (by simp [hb])]
    have hzz : zz u = ((u / 2 : ℕ) : ℤ) := by rw [zz_eq, if_pos h]
    have ha : (u + 1) / 2 = u / 2 := by omega
    rw [ha, hzz]
    generalize u / 2 = k
    simp only [Nat.add_eq, Nat.mul_eq, Nat.succ_eq_add_one]
    push_cast
    rw [hu]
  · have hb : Nat.beq (Nat.mod u 2) 1 = true := by
      show Nat.beq (u % 2) 1 = true; rw [h]; rfl
    rw [if_pos hb]
    have hzz : zz u = -(((u + 1) / 2 : ℕ) : ℤ) := by rw [zz_eq, if_neg (by omega)]
    have ha1 : 1 ≤ (u + 1) / 2 := by omega
    have hsa : 1 ≤ sN * ((u + 1) / 2) := Nat.mul_pos (by omega) (by omega)
    have hlv := lane_val p hp nv hL ρ hρ ((sN : ℤ) * zz u + 1) hf
    simp only [Nat.sub_eq, Nat.mul_eq]
    have e1 : (((sN * ((u + 1) / 2) - 1) * unitQ p ρ : ℕ) : ℤ) = ((sN : ℤ) * (((u + 1) / 2 : ℕ) : ℤ) - 1) * (ZZ p) ^ ρ := by
      push_cast [Nat.cast_sub hsa]; rw [hu]
    have hle : (sN * ((u + 1) / 2) - 1) * unitQ p ρ ≤ p.bones := by
      have : ((((sN * ((u + 1) / 2) - 1) * unitQ p ρ : ℕ)) : ℤ) ≤ (p.bones : ℤ) := by
        rw [e1]; rw [hzz] at hlv; linarith
      exact_mod_cast this
    rw [Nat.cast_sub hle, e1, hzz]
    push_cast; ring

lemma vup_cast (p : Par) (hp : PF p) (sN u : ℕ) (hs : 1 ≤ sN) (ρ : ℕ) (hρ : ρ < p.L) (nv : ℕ) (hL : p.L = nv + 1)
    (hf : 4 * (|(sN : ℤ) * zz u + (sN : ℤ) - 1|) < (p.beta : ℤ)) :
    ((vup p sN u (unitQ p ρ) : ℕ) : ℤ) = (p.bones : ℤ) + ((sN : ℤ) * zz u + (sN : ℤ) - 1) * (ZZ p) ^ ρ := by
  have hu := unitQ_cast p ρ
  unfold vup
  rw [shr_eq]
  simp only [Nat.succ_eq_add_one, pow_one]
  rcases Nat.mod_two_eq_zero_or_one u with h | h
  · have hb : Nat.beq (Nat.mod u 2) 1 = false := by
      show Nat.beq (u % 2) 1 = false; rw [h]; rfl
    rw [if_neg (by simp [hb])]
    have hzz : zz u = ((u / 2 : ℕ) : ℤ) := by rw [zz_eq, if_pos h]
    have ha : (u + 1) / 2 = u / 2 := by omega
    rw [ha, hzz]
    generalize u / 2 = k
    simp only [Nat.add_eq, Nat.mul_eq, Nat.sub_eq]
    have hsa : 1 ≤ sN * k + sN := by omega
    have e1 : (((sN * k + sN - 1) * unitQ p ρ : ℕ) : ℤ) = ((sN : ℤ) * (k : ℤ) + sN - 1) * (ZZ p) ^ ρ := by
      push_cast [Nat.cast_sub hsa]; rw [hu]
    rw [Nat.cast_add, e1]
  · have hb : Nat.beq (Nat.mod u 2) 1 = true := by
      show Nat.beq (u % 2) 1 = true; rw [h]; rfl
    rw [if_pos hb]
    have hzz : zz u = -(((u + 1) / 2 : ℕ) : ℤ) := by rw [zz_eq, if_neg (by omega)]
    have ha1 : 1 ≤ (u + 1) / 2 := by omega
    have hlv := lane_val p hp nv hL ρ hρ ((sN : ℤ) * zz u + (sN : ℤ) - 1) hf
    simp only [Nat.sub_eq, Nat.mul_eq]
    have e1 : (((sN * ((u + 1) / 2 - 1) + 1) * unitQ p ρ : ℕ) : ℤ)
        = ((sN : ℤ) * ((((u + 1) / 2 : ℕ) : ℤ) - 1) + 1) * (ZZ p) ^ ρ := by
      push_cast [Nat.cast_sub ha1]; rw [hu]
    have hle : (sN * ((u + 1) / 2 - 1) + 1) * unitQ p ρ ≤ p.bones := by
      have : ((((sN * ((u + 1) / 2 - 1) + 1) * unitQ p ρ : ℕ)) : ℤ) ≤ (p.bones : ℤ) := by
        rw [e1]; rw [hzz] at hlv; nlinarith
      exact_mod_cast this
    rw [Nat.cast_sub hle, e1, hzz]
    push_cast; ring

end Delta5.N7acc.Q

#print axioms Delta5.N7acc.Q.row2_pack
#print axioms Delta5.N7acc.Q.vlow_cast
#print axioms Delta5.N7acc.Q.vup_cast
