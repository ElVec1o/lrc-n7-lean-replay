import Mathlib
import LRSpectrumFull.Delta5.N7.KC2.Rows1

/-!
# N7.KC2.Rows2: `LtE = lowQ + XL`, `UpE = rowNatQ (upF ..)`, head digits (KC2_IMPL round 2, 2027-01-02)
-/

namespace KC2
open Delta5.N7acc Delta5.N7acc.Q Delta5.N7acc.M1

lemma lzR_lowRow (H : Hdr) (p : Q.Par) (hL : p.L = H.nv + 1) (hun : H.unit = false) (sN jN t : ℕ) (u : ℕ)
    (hyl : H.n + t < p.L) (hρ : t + 1 < p.L) :
    lzR p (lowRow H H.nv sN jN t (zz u)) =
      ((sN : ℤ) * zz u + 1) * (ZZ p) ^ (t + 1) - ((sN * jN : ℕ) : ℤ) * (ZZ p) ^ (H.n + t) := by
  unfold lowRow
  simp only [hun, Bool.false_eq_true, if_false, List.singleton_append]
  rw [ent_lz p H.nv hL _ (by
    intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · simp only [rhoI]; omega
    · simp only [yvI]; omega)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, rhoI, yvI]
  have e1 : t + 2 - 1 = t + 1 := by omega
  have e2 : H.n + (t + 2) - 2 = H.n + t := by omega
  rw [e1, e2]
  push_cast; ring

lemma lzR_upRow (H : Hdr) (p : Q.Par) (hL : p.L = H.nv + 1) (hun : H.unit = false) (sN jN t : ℕ) (u : ℕ)
    (hyl : H.n + t < p.L) (hρ : t + 1 < p.L) :
    lzR p (upRow H H.nv sN jN t (zz u)) =
      ((sN : ℤ) * zz u + (sN : ℤ) - 1) * (ZZ p) ^ (t + 1) - ((sN * jN : ℕ) : ℤ) * (ZZ p) ^ (H.n + t) := by
  unfold upRow
  simp only [hun, Bool.false_eq_true, if_false, List.singleton_append]
  rw [ent_lz p H.nv hL _ (by
    intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · simp only [rhoI]; omega
    · simp only [yvI]; omega)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, rhoI, yvI]
  have e1 : t + 2 - 1 = t + 1 := by omega
  have e2 : H.n + (t + 2) - 2 = H.n + t := by omega
  rw [e1, e2]
  push_cast; ring

lemma LtE_eq (H : Hdr) (p : Q.Par) (kp : KC2.Par) (hp : PF p) (hc : Compat kp p) (hc2 : Compat2 kp p H)
    (hf : HdrFacts H p) (hun : H.unit = false) (jN t u : ℕ) (hs2 : 2 ≤ H.sc.toNat)
    (ht : t + 2 ≤ H.n) (htok : tokOK p H.sc.toNat jN u = true) :
    LtE kp (Nat.mul H.sc.toNat jN) t u = Nat.add (lowQ H p H.sc.toNat (Nat.mul H.sc.toNat jN) t u) p.XL := by
  have hL := hf.hL
  obtain ⟨hsm1, hsm2⟩ := tokOK_small p H.sc.toNat jN u htok
  have hsz : 1 ≤ H.sc.toNat := by omega
  have hyl : H.n + t < p.L := by have := hf.h2nv; omega
  have hρ : t + 1 < p.L := by omega
  have hlq := lowQ_eq H p hp H.nv hL H.sc.toNat jN t u hsz hρ (fun _ => hyl) htok
  obtain ⟨hfit, -⟩ := lowRow_small H p H.nv hL H.sc.toNat jN t u hsz htok
  have hcast := packQ_lz p hp _ hfit
  rw [lzR_lowRow H p hL hun _ jN t u hyl hρ, ← hlq] at hcast
  have hCC := cc_cast H.sc.toNat u p.beta hsm1
  have hab : t + 1 ≠ H.n + t := by omega
  have hls := lane_sum_le p hp (t + 1) (H.n + t) hab hρ hyl
  have hjj : ((H.sc.toNat * jN : ℕ) : ℤ) ≤ (p.beta : ℤ) := by exact_mod_cast hsm2.le
  have hzp := zpow_nn p (H.n + t)
  have hAB : (p.beta : ℤ) * (ZZ p) ^ (t + 1) + ((H.sc.toNat * jN : ℕ) : ℤ) * (ZZ p) ^ (H.n + t) ≤ (p.bones : ℤ) := by
    nlinarith
  unfold LtE
  rw [hc.hZ, hc.hbeta, hc.hW, hc2.hn, hc2.hbp1, hc2.hsc]
  set A := Nat.shiftLeft p.beta (Nat.mul p.W (Nat.succ t)) with hA
  set Bq := Nat.shiftLeft (Nat.mul H.sc.toNat jN) (Nat.mul p.W (Nat.add H.n t)) with hB
  set Cc := Nat.sub (Nat.add (p.beta + 1) (Nat.mul H.sc.toNat (Nat.shiftRight (Nat.succ u) 1)))
      (Nat.mul (Nat.mul 2 (Nat.mod u 2)) (Nat.mul H.sc.toNat (Nat.shiftRight (Nat.succ u) 1))) with hCcdef
  have hle : A + Bq ≤ p.bones + p.XL := by
    have : ((A + Bq : ℕ) : ℤ) ≤ ((p.bones + p.XL : ℕ) : ℤ) := by
      have h1 : (A : ℤ) = (p.beta : ℤ) * (ZZ p) ^ (t + 1) := by rw [hA, shl_unitz] <;> simp
      have h2 : (Bq : ℤ) = ((H.sc.toNat * jN : ℕ) : ℤ) * (ZZ p) ^ (H.n + t) := by rw [hB, shl_unitz] <;> simp
      have hx : (0 : ℤ) ≤ (p.XL : ℤ) := Nat.cast_nonneg _
      push_cast
      push_cast at h1 h2 hAB
      linarith
    exact_mod_cast this
  have hA' : (A : ℤ) = (p.beta : ℤ) * (ZZ p) ^ (t + 1) := by rw [hA, shl_unitz] <;> simp
  have hB' : (Bq : ℤ) = ((H.sc.toNat * jN : ℕ) : ℤ) * (ZZ p) ^ (H.n + t) := by rw [hB, shl_unitz] <;> simp
  have hC' : ((Nat.shiftLeft Cc (Nat.mul p.W (Nat.succ t)) : ℕ) : ℤ) = (Cc : ℤ) * (ZZ p) ^ (t + 1) := by
    rw [shl_unitz]
  have e1 : p.bones + p.XL - A - Bq = p.bones + p.XL - (A + Bq) := Nat.sub_sub _ _ _
  show (p.bones + p.XL - A - Bq) + Nat.shiftLeft Cc (Nat.mul p.W (Nat.succ t))
    = lowQ H p H.sc.toNat (Nat.mul H.sc.toNat jN) t u + p.XL
  rw [e1]
  apply @Nat.cast_injective ℤ
  rw [Nat.cast_add, Nat.cast_sub hle, Nat.cast_add, Nat.cast_add, hC', hCC, Nat.cast_add, hA', hB']
  push_cast at hcast ⊢
  linear_combination (-1 : ℤ) * hcast

lemma UpE_eq (H : Hdr) (p : Q.Par) (kp : KC2.Par) (hp : PF p) (hc : Compat kp p) (hc2 : Compat2 kp p H)
    (hf : HdrFacts H p) (hun : H.unit = false) (jN t u : ℕ) (hs2 : 2 ≤ H.sc.toNat)
    (ht : t + 2 ≤ H.n) (htok : tokOK p H.sc.toNat jN u = true) (jfrow : List ℤ)
    (hj : RowFit p jfrow ∧ ∀ l < p.L, 4 * |cf jfrow l| < (p.beta : ℤ)) (jf : ℕ) (hjf : (jf : ℤ) = lzR p jfrow) :
    UpE kp jf (LtE kp (Nat.mul H.sc.toNat jN) t u) t = rowNatQ p (upF H.nv (upRow H H.nv H.sc.toNat jN t (zz u)) jfrow) := by
  have hL := hf.hL
  have hsz : 1 ≤ H.sc.toNat := by omega
  have hyl : H.n + t < p.L := by have := hf.h2nv; omega
  have hρ : t + 1 < p.L := by omega
  have hlow := LtE_eq H p kp hp hc hc2 hf hun jN t u hs2 ht htok
  obtain ⟨hlfit, -⟩ := lowRow_small H p H.nv hL H.sc.toNat jN t u hsz htok
  obtain ⟨hufit, husm⟩ := upRow_small H p H.nv hL H.sc.toNat jN t u hsz htok
  have hlc := packQ_lz p hp _ hlfit
  have huc := packQ_lz p hp _ hufit
  rw [lzR_lowRow H p hL hun _ jN t u hyl hρ] at hlc
  rw [lzR_upRow H p hL hun _ jN t u hyl hρ] at huc
  have hlq := lowQ_eq H p hp H.nv hL H.sc.toNat jN t u hsz hρ (fun _ => hyl) htok
  rw [← hlq] at hlc
  unfold UpE
  rw [hlow, hc2.hscm2, hc2.hsc, hc.hW]
  apply sub_jf_digit p hp H.nv hL _ jfrow ⟨hufit, husm⟩ hj jf _ hjf
  have hsh := shl_unitz p (H.sc.toNat - 2) (Nat.succ t)
  have e2 : (((H.sc.toNat - 2 : ℕ)) : ℤ) = (H.sc.toNat : ℤ) - 2 := by rw [Nat.cast_sub hs2]; norm_num
  simp only [Nat.add_eq]
  rw [Nat.cast_add, Nat.cast_add, hsh, e2]
  push_cast at hlc huc ⊢
  rw [pow_succ] at *
  linarith

lemma head_digit (p : Q.Par) (hp : PF p) (nv : ℕ) (hL : p.L = nv + 1) (a : ℤ) (ha : 4 * |a| < (p.beta : ℤ)) (x : ℕ)
    (hx : (x : ℤ) = (p.bones : ℤ) + (p.XL : ℤ) + a) : x = rowNatQ p (ent nv [(0, a)]) := by
  have hf' : 4 * (([((0 : ℕ), a)] : List (ℕ × ℤ)).map fun e => |e.2|).sum < (p.beta : ℤ) := by simpa using ha
  have hfit := ent_fit p nv hL _ hf'
  have hc := packQ_lz p hp _ hfit.1
  rw [ent_lz p nv hL _ (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl; have := hp.hL1; simp; omega)] at hc
  rw [rowNatQ_eq]
  apply @Nat.cast_injective ℤ
  push_cast at hc ⊢
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, pow_zero, mul_one] at hc
  rw [hx, hc]; ring

lemma head_up_digit (p : Q.Par) (hp : PF p) (nv : ℕ) (hL : p.L = nv + 1) (b : ℤ) (hb : 4 * |b| < (p.beta : ℤ))
    (jfrow : List ℤ) (hj : RowFit p jfrow ∧ ∀ l < p.L, 4 * |cf jfrow l| < (p.beta : ℤ)) (jf U : ℕ)
    (hjf : (jf : ℤ) = lzR p jfrow) (hU : (U : ℤ) = (p.bones : ℤ) + (p.XL : ℤ) + b) :
    Nat.sub U jf = rowNatQ p (upF nv (ent nv [(0, b)]) jfrow) := by
  have hf' : 4 * (([((0 : ℕ), b)] : List (ℕ × ℤ)).map fun e => |e.2|).sum < (p.beta : ℤ) := by simpa using hb
  have hfit := ent_fit p nv hL _ hf'
  have hc := packQ_lz p hp _ hfit.1
  rw [ent_lz p nv hL _ (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl; have := hp.hL1; simp; omega)] at hc
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, pow_zero, mul_one] at hc
  apply sub_jf_digit p hp nv hL _ jfrow hfit hj jf U hjf
  rw [hU, hc]; ring

/-- `Z + (f - 64)` from the packed window field -/
lemma head_nat (p : Q.Par) (hp : PF p) (nv : ℕ) (hL : p.L = nv + 1) (Z f : ℕ) (hZ : Z = p.bones + p.XL) (a : ℤ)
    (ha : 4 * |a| < (p.beta : ℤ)) (hf : (f : ℤ) = a + 64) :
    ((Nat.sub (Nat.add Z f) 64 : ℕ) : ℤ) = (p.bones : ℤ) + (p.XL : ℤ) + a := by
  have hf' : 4 * (([((0 : ℕ), a)] : List (ℕ × ℤ)).map fun e => |e.2|).sum < (p.beta : ℤ) := by simpa using ha
  have hnn := ent_nonneg p hp nv hL [(0, a)] (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl; have := hp.hL1; simp; omega) hf'
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, pow_zero, mul_one] at hnn
  have hx : (0 : ℤ) ≤ (p.XL : ℤ) := Nat.cast_nonneg _
  have hle : 64 ≤ Z + f := by
    have : (64 : ℤ) ≤ ((Z + f : ℕ) : ℤ) := by push_cast; rw [hZ]; push_cast; linarith
    exact_mod_cast this
  simp only [Nat.sub_eq, Nat.add_eq]
  rw [Nat.cast_sub hle, Nat.cast_add, hf, hZ]; push_cast; ring

/-- the token guard of KC2 against `tokOK` -/
lemma guard_tok (H : Hdr) (p : Q.Par) (kp : KC2.Par) (hc2 : Compat2 kp p H) (hc : Compat kp p) (j u : ℕ)
    (h : Nat.sub (Nat.add (Nat.mul kp.sc u) (Nat.add kp.c2sc1 (Nat.mul kp.sc j))) kp.QLIM = 0) :
    tokOK p H.sc.toNat j u = true := by
  have e : Nat.add kp.c2sc1 (Nat.mul kp.sc j) = 2 * H.sc.toNat + 1 + H.sc.toNat * j := by
    rw [hc2.hc2sc1, hc2.hsc]; rfl
  rw [e, hc2.hsc] at h
  exact tokOK_of_guard kp p hc hc2.hQLIM H.sc.toNat j u _ rfl h

end KC2
