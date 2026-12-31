import Mathlib
import LRSpectrumFull.Delta5.N7.WLeafRV3

/-!
# N7.WLeafRV4: validity facets and `jf` of the kind-0 witness, branch `bid > 0` (RDSOUND_R5)
-/

namespace Delta5.N7acc.Q
open Delta5.N7acc

def dN (bid q : ℕ) : ℕ := (bid / 4 ^ q) % 4

lemma dN_le (bid q : ℕ) : dN bid q ≤ 3 := by unfold dN; omega

/-- packed `jf` (unbiased), branch `bid > 0` -/
def jfPos (p : Par) (bid k cnt : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0
    (fun q acc => Nat.add acc (Nat.mul (Nat.mul 2 (Nat.mod (Nat.div bid (Nat.pow 4 q)) 4)) (unitQ p (rhoI (k + 2 + q))))) cnt

/-- packed validity facet table, branch `bid > 0` -/
def valPos (p : Par) (sc bid k jf cnt : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0
    (fun q acc =>
      Nat.add acc (Nat.shiftLeft
        (Nat.add (Nat.sub (Nat.add p.bones (Nat.mul (Nat.mul sc (Nat.mod (Nat.div bid (Nat.pow 4 q)) 4)) (unitQ p (rhoI (k + 2 + q))))) jf) p.XL)
        (Nat.mul p.RS q))) cnt

/-- semantic `jf` entries -/
def jfEs (bid k cnt : ℕ) : List (ℕ × ℤ) := (List.range cnt).map fun q => (rhoI (k + 2 + q), 2 * ((dN bid q : ℕ) : ℤ))

def valRowP (nv : ℕ) (sc : ℤ) (jf : Row) (ρ : ℕ) (d : ℤ) : Row := mk nv fun t => (if t = ρ then d * sc else 0) - cf jf t

lemma jfPos_succ (p : Par) (bid k m : ℕ) :
    jfPos p bid k (m + 1) = jfPos p bid k m + 2 * dN bid m * unitQ p (rhoI (k + 2 + m)) := rfl

lemma jfPos_cast (p : Par) (bid k : ℕ) : ∀ m, ((jfPos p bid k m : ℕ) : ℤ) =
    (((List.range m).map fun q => (2 * ((dN bid q : ℕ) : ℤ)) * (ZZ p) ^ (rhoI (k + 2 + q)))).sum := by
  intro m
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [jfPos_succ, List.range_succ, List.map_append, List.sum_append]
    push_cast
    rw [ih, unitQ_cast]
    simp

lemma jf_lz (p : Par) (nv : ℕ) (hL : p.L = nv + 1) (bid k cnt : ℕ) (hk : k + cnt < p.L) :
    lzR p (ent nv (jfEs bid k cnt)) = ((jfPos p bid k cnt : ℕ) : ℤ) := by
  rw [ent_lz p nv hL _ (by
    intro e he
    simp only [jfEs, List.mem_map, List.mem_range] at he
    obtain ⟨q, hq, rfl⟩ := he
    unfold rhoI; omega), jfPos_cast]
  unfold jfEs
  rw [List.map_map]
  rfl

lemma jfEs_abs (bid k cnt : ℕ) : ((jfEs bid k cnt).map fun e => |e.2|).sum ≤ 6 * (cnt : ℤ) := by
  have : ∀ m, (((jfEs bid k m).map fun e => |e.2|).sum : ℤ) ≤ 6 * (m : ℤ) := by
    intro m
    induction m with
    | zero => simp [jfEs]
    | succ m ih =>
      have e : jfEs bid k (m + 1) = jfEs bid k m ++ [(rhoI (k + 2 + m), 2 * ((dN bid m : ℕ) : ℤ))] := by
        unfold jfEs; rw [List.range_succ, List.map_append]; rfl
      rw [e, List.map_append, List.sum_append]
      have h3 := dN_le bid m
      have h3' : ((dN bid m : ℕ) : ℤ) ≤ 3 := by exact_mod_cast h3
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℤ) ≤ 2), abs_of_nonneg (Nat.cast_nonneg _)]
      push_cast
      linarith
  exact this cnt

/-- the row of the `q`-th validity facet -/
lemma valRow_pack (p : Par) (hp : PF p) (nv : ℕ) (hL : p.L = nv + 1) (sN bid k cnt : ℕ) (q : ℕ) (hq : q < cnt)
    (hk : k + cnt < p.L) (hB : 4 * (3 * (sN : ℤ) + 6 * (cnt : ℤ)) < (p.beta : ℤ)) :
    let jfS := ent nv (jfEs bid k cnt)
    let jfN := jfPos p bid k cnt
    RowFit p (valRowP nv (sN : ℤ) jfS (rhoI (k + 2 + q)) ((dN bid q : ℕ) : ℤ)) ∧
    Nat.add (Nat.sub (Nat.add p.bones (Nat.mul (Nat.mul sN (Nat.mod (Nat.div bid (Nat.pow 4 q)) 4)) (unitQ p (rhoI (k + 2 + q))))) jfN) p.XL
      = rowNatQ p (valRowP nv (sN : ℤ) jfS (rhoI (k + 2 + q)) ((dN bid q : ℕ) : ℤ)) := by
  intro jfS jfN
  have hρ : rhoI (k + 2 + q) < p.L := by unfold rhoI; omega
  have hd := dN_le bid q
  have hd' : ((dN bid q : ℕ) : ℤ) ≤ 3 := by exact_mod_cast hd
  have hd0 : (0 : ℤ) ≤ ((dN bid q : ℕ) : ℤ) := Nat.cast_nonneg _
  have hsz : (0 : ℤ) ≤ (sN : ℤ) := Nat.cast_nonneg _
  have hjf := jfEs_abs bid k cnt
  have hjfc : ∀ l < p.L, |cf jfS l| ≤ 6 * (cnt : ℤ) := by
    intro l hl
    show |cf (ent nv (jfEs bid k cnt)) l| ≤ _
    rw [cf_ent nv _ l (by omega)]
    exact (abs_Sf_le _ l).trans hjf
  have hfit : RowFit p (valRowP nv (sN : ℤ) jfS (rhoI (k + 2 + q)) ((dN bid q : ℕ) : ℤ)) := by
    apply mk_fit p nv hL
    intro l hl
    have h1 := hjfc l hl
    have h2 : |(if l = rhoI (k + 2 + q) then ((dN bid q : ℕ) : ℤ) * (sN : ℤ) else 0)| ≤ 3 * (sN : ℤ) := by
      split_ifs
      · rw [abs_of_nonneg (by positivity)]; nlinarith
      · simp
    have h3 := abs_sub (if l = rhoI (k + 2 + q) then ((dN bid q : ℕ) : ℤ) * (sN : ℤ) else 0) (cf jfS l)
    have hc0 : (0 : ℤ) ≤ (cnt : ℤ) := Nat.cast_nonneg _
    have := abs_nonneg (cf jfS l)
    nlinarith
  refine ⟨hfit, ?_⟩
  have hlz : lzR p (valRowP nv (sN : ℤ) jfS (rhoI (k + 2 + q)) ((dN bid q : ℕ) : ℤ))
      = ((dN bid q : ℕ) : ℤ) * sN * (ZZ p) ^ (rhoI (k + 2 + q)) - (jfN : ℤ) := by
    unfold valRowP
    rw [lz_mk p nv hL]
    simp only [sub_mul, Finset.sum_sub_distrib]
    rw [← jf_lz p nv hL bid k cnt hk]
    unfold lzR
    congr 1
    simp only [ite_mul, zero_mul]
    rw [Finset.sum_ite_eq']
    simp [Finset.mem_range, hρ]
  have hP := packQ_lz p hp _ hfit
  rw [hlz] at hP
  have hu := unitQ_cast p (rhoI (k + 2 + q))
  have hnn : (0 : ℤ) ≤ ((packQ p (valRowP nv (sN : ℤ) jfS (rhoI (k + 2 + q)) ((dN bid q : ℕ) : ℤ)) : ℕ) : ℤ) := Nat.cast_nonneg _
  unfold rowNatQ
  show Nat.add (Nat.sub _ jfN) p.XL = Nat.add _ p.XL
  congr 1
  apply sub_of_cast
  have e : ((Nat.add p.bones (Nat.mul (Nat.mul sN (dN bid q)) (unitQ p (rhoI (k + 2 + q)))) : ℕ) : ℤ)
      = (p.bones : ℤ) + (sN : ℤ) * ((dN bid q : ℕ) : ℤ) * (ZZ p) ^ (rhoI (k + 2 + q)) := by
    simp only [Nat.add_eq, Nat.mul_eq]; push_cast; rw [hu]
  have e2 : (Nat.add p.bones (Nat.mul (Nat.mul sN (Nat.mod (Nat.div bid (Nat.pow 4 q)) 4)) (unitQ p (rhoI (k + 2 + q)))))
      = (Nat.add p.bones (Nat.mul (Nat.mul sN (dN bid q)) (unitQ p (rhoI (k + 2 + q))))) := rfl
  rw [e2, e]
  rw [hP]
  ring

lemma valPos_succ (p : Par) (sc bid k jf m : ℕ) :
    valPos p sc bid k jf (m + 1) = (addRow p (valPos p sc bid k jf m, m)
      (Nat.add (Nat.sub (Nat.add p.bones (Nat.mul (Nat.mul sc (Nat.mod (Nat.div bid (Nat.pow 4 m)) 4)) (unitQ p (rhoI (k + 2 + m))))) jf) p.XL)).1 := rfl

lemma valPos_tab (p : Par) (hp : PF p) (nv : ℕ) (hL : p.L = nv + 1) (sN bid k cnt : ℕ)
    (hk : k + cnt < p.L) (hB : 4 * (3 * (sN : ℤ) + 6 * (cnt : ℤ)) < (p.beta : ℤ)) :
    ∀ m ≤ cnt, TabInv p (valPos p sN bid k (jfPos p bid k cnt) m) m
      ((List.range m).map fun q => rowNatQ p (valRowP nv (sN : ℤ) (ent nv (jfEs bid k cnt)) (rhoI (k + 2 + q)) ((dN bid q : ℕ) : ℤ))) := by
  intro m
  induction m with
  | zero => intro _; simpa [valPos] using tabInv_nil p
  | succ m ih =>
    intro hm
    have hmc : m < cnt := by omega
    obtain ⟨hfit, hx⟩ := valRow_pack p hp nv hL sN bid k cnt m hmc hk hB
    have hlt := (validRow_rowNatQ p hp _ hfit).1
    have := tabInv_add p hp _ m _ (ih (by omega)) _ hlt
    rw [valPos_succ, hx, List.range_succ, List.map_append, List.map_cons, List.map_nil]
    exact this

end Delta5.N7acc.Q

#print axioms Delta5.N7acc.Q.jf_lz
#print axioms Delta5.N7acc.Q.valRow_pack
#print axioms Delta5.N7acc.Q.valPos_tab
