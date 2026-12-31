import Mathlib
import LRSpectrumFull.Delta5.N7.WLeafRV6

/-!
# N7.WLeafRV7: the semantic `jf`/validity pieces of `k0` against the packed builders (RDSOUND_R5)
-/

namespace Delta5.N7acc.Q
open Delta5.N7acc

/-- the `(jf, val)` pair of `k0` (literal copy of the `jfval` block) -/
def jvSem (H : Hdr) (bid k : ℕ) : Row × List Row :=
  let nv := H.nv
  let sc := H.sc
  let gs : List ℕ := (List.range (H.n - 1 - k)).map (· + (k + 2))
  if 0 < bid then
    let ds : List ℤ := (List.range gs.length).map fun q => (((bid / 4 ^ q) % 4 : ℕ) : ℤ)
    let jf := ent nv ((gs.zip ds).map fun p => (rhoI p.1, 2 * p.2))
    (jf, (gs.zip ds).map fun p => mk nv fun t => (if t = rhoI p.1 then p.2 * sc else 0) - cf jf t)
  else
    let st := gs.foldr (fun gq (acc : Row × List Row × Bool) =>
      let l := acc.1
      let e := ent nv [(rhoI gq, 1)]
      let l' := mk nv fun t => 2 * cf l t + 2 * cf e t
      let v := if acc.2.2 then acc.2.1 else acc.2.1 ++ [mk nv fun t => - cf l t + (sc - 2) * cf e t]
      (l', v, false)) (ent nv [], [], true)
    (st.1, st.2.1)

lemma k0_unfold (H : Hdr) (bid k w : ℕ) (ms : List ℤ) :
    k0 H bid k w ms = match H.wins[w]? with
      | none => none
      | some (j, a8, b8) =>
        some { val := (jvSem H bid k).2,
               lows := ent H.nv [(0, a8)] :: (((List.range k).map (· + 2)).zip ms).map fun p =>
                 ent H.nv ([(rhoI p.1, H.sc * p.2 + 1)] ++ (if H.unit then [] else [(yvI H.n p.1, -H.sc * j)])),
               ups := ent H.nv [(0, b8)] :: (((List.range k).map (· + 2)).zip ms).map fun p =>
                 ent H.nv ([(rhoI p.1, H.sc * p.2 + H.sc - 1)] ++ (if H.unit then [] else [(yvI H.n p.1, -H.sc * j)])),
               jf := (jvSem H bid k).1, jz := (jvSem H bid k).1.all (· == 0) } := by
  unfold k0
  cases H.wins[w]? with
  | none => rfl
  | some r => obtain ⟨j, a8, b8⟩ := r; rfl

/-- packed `(jf, table, count)` -/
def jvP (H : Hdr) (p : Par) (sN bid k : ℕ) : ℕ × ℕ × ℕ :=
  if 0 < bid then (jfPos p bid k (H.n - 1 - k), valPos p sN bid k (jfPos p bid k (H.n - 1 - k)) (H.n - 1 - k), H.n - 1 - k)
  else jvZero p H.n sN (H.n - 1 - k)

lemma Sf_nonneg (es : List (ℕ × ℤ)) (h : ∀ e ∈ es, 0 ≤ e.2) (l : ℕ) : 0 ≤ Sf es l := by
  induction es with
  | nil => simp [Sf_nil]
  | cons e es ih =>
    rw [Sf_cons]
    have h1 : 0 ≤ e.2 := h e (by simp)
    have h2 := ih (fun e' he' => h e' (by simp [he']))
    have : 0 ≤ (if e.1 = l then e.2 else 0) := by split_ifs <;> simp [h1]
    linarith

structure JvOK (p : Par) (nv : ℕ) (jP : ℕ × ℕ × ℕ) (jS : Row × List Row) : Prop where
  lz : ((jP.1 : ℕ) : ℤ) = lzR p jS.1
  nonneg : ∀ l < p.L, 0 ≤ cf jS.1 l
  fit : RowFit p jS.1 ∧ ∀ l < p.L, 4 * |cf jS.1 l| < (p.beta : ℤ)
  tab : TabInv p jP.2.1 jP.2.2 (jS.2.map (rowNatQ p))
  vfit : ∀ r ∈ jS.2, RowFit p r

lemma gs_zip (bid k cnt : ℕ) (nv : ℕ) (sc : ℤ) (jf : Row) :
    let gs : List ℕ := (List.range cnt).map (· + (k + 2))
    let ds : List ℤ := (List.range gs.length).map fun q => (((bid / 4 ^ q) % 4 : ℕ) : ℤ)
    ((gs.zip ds).map fun p => (rhoI p.1, 2 * p.2)) = jfEs bid k cnt ∧
    ((gs.zip ds).map fun p => mk nv fun t => (if t = rhoI p.1 then p.2 * sc else 0) - cf jf t)
      = (List.range cnt).map (fun q => valRowP nv sc jf (rhoI (k + 2 + q)) ((dN bid q : ℕ) : ℤ)) := by
  intro gs ds
  have hl : gs.length = cnt := by simp [gs]
  have hz : gs.zip ds = (List.range cnt).map (fun q => (q + (k + 2), (((bid / 4 ^ q) % 4 : ℕ) : ℤ))) := by
    simp only [gs, ds, hl]
    rw [List.zip_map']
  rw [hz]
  constructor
  · unfold jfEs
    rw [List.map_map]
    apply List.map_congr_left; intro q _; simp [Function.comp, dN, Nat.add_comm]
  · rw [List.map_map]
    apply List.map_congr_left; intro q _; simp [Function.comp, valRowP, dN, Nat.add_comm]

lemma jvSem_pos (H : Hdr) (bid k : ℕ) (hb : 0 < bid) :
    jvSem H bid k = (ent H.nv (jfEs bid k (H.n - 1 - k)),
      (List.range (H.n - 1 - k)).map (fun q => valRowP H.nv H.sc (ent H.nv (jfEs bid k (H.n - 1 - k))) (rhoI (k + 2 + q)) ((dN bid q : ℕ) : ℤ))) := by
  obtain ⟨h1, h2⟩ := gs_zip bid k (H.n - 1 - k) H.nv H.sc (ent H.nv (jfEs bid k (H.n - 1 - k)))
  unfold jvSem
  rw [if_pos hb]
  simp only []
  rw [h1, ← h2]

lemma gs_tailG (H : Hdr) (k : ℕ) (hk : k < H.n) :
    (List.range (H.n - 1 - k)).map (· + (k + 2)) = tailG H.n (H.n - 1 - k) := by
  unfold tailG
  apply List.map_congr_left; intro i _; omega

lemma jvSem_zero (H : Hdr) (bid k : ℕ) (hb : ¬ 0 < bid) (hk : k < H.n) :
    jvSem H bid k = ((zst H.nv H.sc H.n (H.n - 1 - k)).1, (zst H.nv H.sc H.n (H.n - 1 - k)).2.1) := by
  unfold jvSem
  rw [if_neg hb]
  simp only []
  rw [gs_tailG H k hk]
  rfl

end Delta5.N7acc.Q

#print axioms Delta5.N7acc.Q.k0_unfold
#print axioms Delta5.N7acc.Q.jvSem_pos
#print axioms Delta5.N7acc.Q.jvSem_zero
