import Mathlib
import LRSpectrumFull.Delta5.N7.WLeafRV4

/-!
# N7.WLeafRV5: validity facets and `jf` of the kind-0 witness, branch `bid = 0` (RDSOUND_R5)
-/

namespace Delta5.N7acc.Q
open Delta5.N7acc

/-- semantic step of the `bid = 0` branch of `k0` -/
def zstep (nv : ℕ) (sc : ℤ) (gq : ℕ) (acc : Row × List Row × Bool) : Row × List Row × Bool :=
  (mk nv fun t => 2 * cf acc.1 t + 2 * cf (ent nv [(rhoI gq, 1)]) t,
   (if acc.2.2 then acc.2.1 else acc.2.1 ++ [mk nv fun t => - cf acc.1 t + (sc - 2) * cf (ent nv [(rhoI gq, 1)]) t]),
   false)

/-- the last `s` elements `n + 1 - s, ..., n` -/
def tailG (n s : ℕ) : List ℕ := (List.range s).map fun i => n + 1 - s + i

def zst (nv : ℕ) (sc : ℤ) (n s : ℕ) : Row × List Row × Bool :=
  (tailG n s).foldr (zstep nv sc) (ent nv [], [], true)

lemma tailG_succ (n s : ℕ) (hs : s ≤ n) : tailG n (s + 1) = (n - s) :: tailG n s := by
  unfold tailG
  rw [List.range_succ_eq_map, List.map_cons, List.map_map]
  congr 1
  · omega
  · apply List.map_congr_left; intro a _; simp [Function.comp]; omega

lemma zst_zero (nv : ℕ) (sc : ℤ) (n : ℕ) : zst nv sc n 0 = (ent nv [], [], true) := by
  simp [zst, tailG]

lemma zst_succ (nv : ℕ) (sc : ℤ) (n s : ℕ) (hs : s ≤ n) :
    zst nv sc n (s + 1) = zstep nv sc (n - s) (zst nv sc n s) := by
  unfold zst; rw [tailG_succ n s hs, List.foldr_cons]

/-- packed state of the `bid = 0` branch -/
def jvZero (p : Par) (n sc cnt : ℕ) : ℕ × ℕ × ℕ :=
  Nat.rec (motive := fun _ => ℕ × ℕ × ℕ) (0, 0, 0)
    (fun s st =>
      let e := unitQ p (rhoI (n - s))
      let l := st.1
      let l' := Nat.add (Nat.mul 2 l) (Nat.mul 2 e)
      if Nat.beq s 0 then (l', 0, 0)
      else (l', Nat.add st.2.1 (Nat.shiftLeft (Nat.add (Nat.sub (Nat.add p.bones (Nat.mul (Nat.sub sc 2) e)) l) p.XL) (Nat.mul p.RS st.2.2)),
        Nat.succ st.2.2)) cnt

lemma jvZero_zero (p : Par) (n sc : ℕ) : jvZero p n sc 0 = (0, 0, 0) := rfl

lemma jvZero_succ (p : Par) (n sc s : ℕ) : jvZero p n sc (s + 1) =
    (let st := jvZero p n sc s
     let e := unitQ p (rhoI (n - s))
     let l := st.1
     let l' := Nat.add (Nat.mul 2 l) (Nat.mul 2 e)
     if Nat.beq s 0 then (l', 0, 0)
      else (l', Nat.add st.2.1 (Nat.shiftLeft (Nat.add (Nat.sub (Nat.add p.bones (Nat.mul (Nat.sub sc 2) e)) l) p.XL) (Nat.mul p.RS st.2.2)),
        Nat.succ st.2.2)) := rfl

lemma cf_unit (nv ρ t : ℕ) (ht : t < nv + 1) : cf (ent nv [(ρ, 1)]) t = if ρ = t then 1 else 0 := by
  rw [cf_ent nv _ t ht]; simp [Sf]

lemma lz_unit (p : Par) (nv : ℕ) (hL : p.L = nv + 1) (ρ : ℕ) (hρ : ρ < p.L) :
    lzR p (ent nv [(ρ, 1)]) = (ZZ p) ^ ρ := by
  rw [ent_lz p nv hL _ (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl; exact hρ)]
  simp

/-- the invariant of the `bid = 0` loop -/
structure ZInv (p : Par) (nv : ℕ) (sc : ℤ) (n s : ℕ) (N : ℕ × ℕ × ℕ) (S : Row × List Row × Bool) : Prop where
  lz : ((N.1 : ℕ) : ℤ) = lzR p S.1
  bnd : ∀ t < p.L, 0 ≤ cf S.1 t ∧ cf S.1 t ≤ 2 ^ (s + 1) - 2
  tab : TabInv p N.2.1 N.2.2 (S.2.1.map (rowNatQ p))
  fit : ∀ r ∈ S.2.1, RowFit p r
  flag : S.2.2 = true ↔ s = 0
  len : S.1.length = nv + 1

lemma zinv_zero (p : Par) (nv : ℕ) (sN : ℕ) (n : ℕ) (hL : p.L = nv + 1) :
    ZInv p nv (sN : ℤ) n 0 (jvZero p n sN 0) (zst nv (sN : ℤ) n 0) := by
  rw [jvZero_zero, zst_zero]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have : lzR p (ent nv []) = 0 := by
      rw [ent_lz p nv hL _ (by simp)]; simp
    simp [this]
  · intro t ht
    rw [cf_ent nv _ t (by omega)]
    simp [Sf]
  · simpa using tabInv_nil p
  · intro r hr; simp at hr
  · simp
  · unfold ent; exact length_mk _ _

lemma zinv_succ (p : Par) (hp : PF p) (nv : ℕ) (hL : p.L = nv + 1) (sN n s cnt : ℕ) (hs2 : 2 ≤ sN)
    (hn : n ≤ p.L) (hsn : s + 1 ≤ cnt) (hcn : cnt < n)
    (hB : 4 * (2 ^ (cnt + 1) + (sN : ℤ)) < (p.beta : ℤ)) (hS : ZInv p nv (sN : ℤ) n s (jvZero p n sN s) (zst nv (sN : ℤ) n s)) :
    ZInv p nv (sN : ℤ) n (s + 1) (jvZero p n sN (s + 1)) (zst nv (sN : ℤ) n (s + 1)) := by
  have hρ : rhoI (n - s) < p.L := by unfold rhoI; omega
  have hsz : (2 : ℤ) ≤ (sN : ℤ) := by exact_mod_cast hs2
  have hsn' : s ≤ n := by omega
  rw [zst_succ nv _ n s hsn', jvZero_succ]
  set S := zst nv (sN : ℤ) n s with hSdef
  set N := jvZero p n sN s with hNdef
  obtain ⟨hlz, hbnd, htab, hfit, hflag⟩ := hS
  have hpow : (2 : ℤ) ^ (s + 1) ≤ 2 ^ (cnt) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hpow2 : (2 : ℤ) ^ (s + 1 + 1) ≤ 2 ^ (cnt + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hcnt1 : (0 : ℤ) < 2 ^ (cnt + 1) := by positivity
  have hz1 : (0 : ℤ) < 2 ^ (s + 1) := by positivity
  have hE := unitQ_cast p (rhoI (n - s))
  have hlzE := lz_unit p nv hL (rhoI (n - s)) hρ
  -- the new l row
  have hl'lz : lzR p (mk nv fun t => 2 * cf S.1 t + 2 * cf (ent nv [(rhoI (n - s), 1)]) t)
      = 2 * lzR p S.1 + 2 * (ZZ p) ^ (rhoI (n - s)) := by
    rw [lz_mk p nv hL, ← hlzE]
    unfold lzR
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro l _; ring
  have hl'cast : (((Nat.add (Nat.mul 2 N.1) (Nat.mul 2 (unitQ p (rhoI (n - s))))) : ℕ) : ℤ)
      = lzR p (mk nv fun t => 2 * cf S.1 t + 2 * cf (ent nv [(rhoI (n - s), 1)]) t) := by
    rw [hl'lz]; simp only [Nat.add_eq, Nat.mul_eq]; push_cast; rw [hlz, hE]
  have hbnd' : ∀ t < p.L, 0 ≤ cf (mk nv fun t => 2 * cf S.1 t + 2 * cf (ent nv [(rhoI (n - s), 1)]) t) t ∧
      cf (mk nv fun t => 2 * cf S.1 t + 2 * cf (ent nv [(rhoI (n - s), 1)]) t) t ≤ 2 ^ (s + 1 + 1) - 2 := by
    intro t ht
    rw [cf_mk nv t _ (by omega), cf_unit nv _ t (by omega)]
    obtain ⟨b1, b2⟩ := hbnd t ht
    have e2 : (2 : ℤ) ^ (s + 1 + 1) = 2 * 2 ^ (s + 1) := by ring
    split_ifs <;> constructor <;> nlinarith
  -- the val row
  have hrowfit : RowFit p (mk nv fun t => - cf S.1 t + ((sN : ℤ) - 2) * cf (ent nv [(rhoI (n - s), 1)]) t) := by
    apply mk_fit p nv hL
    intro t ht
    rw [cf_unit nv _ t (by omega)]
    obtain ⟨b1, b2⟩ := hbnd t ht
    have e1 : (2 : ℤ) ^ (cnt + 1) = 2 * 2 ^ cnt := by ring
    have hc0 : (0 : ℤ) < 2 ^ cnt := by positivity
    rw [abs_lt]
    split_ifs <;> constructor <;> linarith
  have hrowlz : lzR p (mk nv fun t => - cf S.1 t + ((sN : ℤ) - 2) * cf (ent nv [(rhoI (n - s), 1)]) t)
      = - lzR p S.1 + ((sN : ℤ) - 2) * (ZZ p) ^ (rhoI (n - s)) := by
    rw [lz_mk p nv hL, ← hlzE]
    unfold lzR
    rw [← Finset.sum_neg_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro l _; ring
  by_cases hs0 : s = 0
  · subst hs0
    have hf : S.2.2 = true := hflag.2 rfl
    have hv : S.2.1 = [] := by rw [hSdef, zst_zero]
    have hb0 : Nat.beq 0 0 = true := rfl
    simp only [zstep, hf, if_true, hv, hb0]
    refine ⟨?_, hbnd', ?_, ?_, ?_, ?_⟩
    · simpa using hl'cast
    · simpa using tabInv_nil p
    · intro r hr; simp at hr
    · simp
    · exact length_mk _ _
  · have hf : S.2.2 = false := by
      by_contra h
      have : S.2.2 = true := by simpa using h
      exact hs0 (hflag.1 this)
    have hb0 : Nat.beq s 0 = false := by
      cases h : Nat.beq s 0
      · rfl
      · exact absurd (Nat.eq_of_beq_eq_true h) hs0
    simp only [zstep, hf, hb0]
    simp only [Bool.false_eq_true, if_false]
    -- the packed row
    have hP := packQ_lz p hp _ hrowfit
    rw [hrowlz] at hP
    have hnn : (0 : ℤ) ≤ ((packQ p (mk nv fun t => - cf S.1 t + ((sN : ℤ) - 2) * cf (ent nv [(rhoI (n - s), 1)]) t) : ℕ) : ℤ) := Nat.cast_nonneg _
    have hx : Nat.add (Nat.sub (Nat.add p.bones (Nat.mul (Nat.sub sN 2) (unitQ p (rhoI (n - s))))) N.1) p.XL
        = rowNatQ p (mk nv fun t => - cf S.1 t + ((sN : ℤ) - 2) * cf (ent nv [(rhoI (n - s), 1)]) t) := by
      unfold rowNatQ
      congr 1
      apply sub_of_cast
      have e : ((Nat.add p.bones (Nat.mul (Nat.sub sN 2) (unitQ p (rhoI (n - s)))) : ℕ) : ℤ)
          = (p.bones : ℤ) + ((sN : ℤ) - 2) * (ZZ p) ^ (rhoI (n - s)) := by
        simp only [Nat.add_eq, Nat.mul_eq, Nat.sub_eq]; push_cast [Nat.cast_sub hs2]; rw [hE]
      rw [e, hP, hlz]; ring
    have hlt := (validRow_rowNatQ p hp _ hrowfit).1
    have hT := tabInv_add p hp N.2.1 N.2.2 _ htab _ hlt
    refine ⟨?_, hbnd', ?_, ?_, ?_, ?_⟩
    · simpa using hl'cast
    · rw [List.map_append, List.map_cons, List.map_nil, ← hx] at *
      simpa [addRow] using hT
    · intro r hr
      rcases List.mem_append.1 hr with h | h
      · exact hfit r h
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rw [h]; exact hrowfit
    · simp
    · exact length_mk _ _

/-- the loop invariant holds for every `s ≤ cnt` -/
lemma zinv_all (p : Par) (hp : PF p) (nv : ℕ) (hL : p.L = nv + 1) (sN n cnt : ℕ) (hs2 : 2 ≤ sN)
    (hn : n ≤ p.L) (hcn : cnt < n) (hB : 4 * (2 ^ (cnt + 1) + (sN : ℤ)) < (p.beta : ℤ)) :
    ∀ s ≤ cnt, ZInv p nv (sN : ℤ) n s (jvZero p n sN s) (zst nv (sN : ℤ) n s) := by
  intro s
  induction s with
  | zero => intro _; exact zinv_zero p nv sN n hL
  | succ s ih => intro hs; exact zinv_succ p hp nv hL sN n s cnt hs2 hn hs hcn hB (ih (by omega))

end Delta5.N7acc.Q

#print axioms Delta5.N7acc.Q.zinv_zero
#print axioms Delta5.N7acc.Q.zinv_succ
