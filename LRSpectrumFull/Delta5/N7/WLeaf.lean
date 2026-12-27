import Mathlib
import LRSpectrumFull.Delta5.N7.AccFarkas

/-!
# N7.WLeaf: Lean checker for the cut-plane tree certificates with Farkas leaves (LEAN_WLEAF, 2026-12-26)

Semantics = the Rust checker `n7check10` (`K7_CLOSE/chk10/src/main.rs`, functions `facets`, `walk`):
a cell is a list of integer rows (`evalRow >= 0`); a node has a witness (kind 0 or 2) giving a facet list `fs`;
cuts peel one facet (`2` = `h = F_i`, `11` = `h = 65536 F_i - e`, `5` = dead facet proven on the cell); the child
subtree lives on `rows ++ [-h]`, the continuation on `rows ++ [h]`; the leaf (flag 0) proves every facet that was not cut,
flag 1 proves `-last >= 0` on the rows before the last cut (a degenerate cell), flag 2 is a nested walk,
flag 3 is the sandwich leaf (kind 0 only: an affine `T` with `low_a <= T <= up_b - jf`, `fkOK_sound` (through the vector form `fkFast`) + `sandwich_pairs`).
Every leaf fact carries its Farkas multipliers (`fkOK`); nothing is searched in Lean.

`runChunk_sound`: a chunk that checks gives `Sem nv rows outs`: every point of the box inside the cell lies in the
region of a leaf witness (all its facets `>= 0`), or on a degenerate hyperplane (`evalRow l = 0`), or in the cell of a
hole (a link to another chunk).  The link from `Region` to the lonely-runner statement `St` is NOT in this file.
Mathlib + `AccFarkas` only.  No sorry, no axiom, no native_decide.
-/

namespace Delta5.N7acc

abbrev Row := List ℤ

/-- row from a coefficient function (constant first) -/
def mk (nv : ℕ) (g : ℕ → ℤ) : Row := (List.range (nv + 1)).map g

lemma cf_mk (nv t : ℕ) (g : ℕ → ℤ) (ht : t < nv + 1) : cf (mk nv g) t = g t := by
  simp [mk, cf, List.getD_eq_getElem?_getD, ht]

lemma eval_mk (nv : ℕ) (g : ℕ → ℤ) (x : ℕ → ℝ) : evalRow nv (mk nv g) x = lin nv g x := by
  unfold evalRow lin
  rw [cf_mk nv 0 g (by omega)]
  congr 1
  apply Finset.sum_congr rfl
  intro v hv
  rw [cf_mk nv (v + 1) g (by have := Finset.mem_range.1 hv; omega)]

lemma eval_def (nv : ℕ) (r : Row) (x : ℕ → ℝ) : evalRow nv r x = lin nv (cf r) x := rfl

def rneg (nv : ℕ) (a : Row) : Row := mk nv fun t => - cf a t
def rsub (nv : ℕ) (a b : Row) : Row := mk nv fun t => cf a t - cf b t
def rshift (nv : ℕ) (a : Row) (e : ℕ) : Row := mk nv fun t => 65536 * cf a t - (if t = 0 then (e : ℤ) else 0)

lemma eval_rneg (nv : ℕ) (a : Row) (x : ℕ → ℝ) : evalRow nv (rneg nv a) x = - evalRow nv a x := by
  rw [rneg, eval_mk, eval_def]
  unfold lin
  simp [Finset.sum_neg_distrib]
  ring

lemma eval_rsub (nv : ℕ) (a b : Row) (x : ℕ → ℝ) : evalRow nv (rsub nv a b) x = evalRow nv a x - evalRow nv b x := by
  rw [rsub, eval_mk, lin_sub]; rfl

lemma eval_rshift (nv : ℕ) (a : Row) (e : ℕ) (x : ℕ → ℝ) :
    evalRow nv (rshift nv a e) x = 65536 * evalRow nv a x - e := by
  rw [rshift, eval_mk, eval_def]
  unfold lin
  simp [mul_add, Finset.mul_sum, mul_assoc, sub_mul, Finset.sum_sub_distrib]
  ring

/-- sparse entries as a row -/
def ent (nv : ℕ) (es : List (ℕ × ℤ)) : Row := mk nv fun t => (es.map fun p => if p.1 = t then p.2 else 0).sum

/-- zigzag decoding of signed tokens -/
def zz (u : ℕ) : ℤ := if u % 2 = 0 then ((u / 2 : ℕ) : ℤ) else -(((u + 1) / 2 : ℕ) : ℤ)

/-! ### header, witnesses, facets -/

structure Hdr where
  nv : ℕ
  n : ℕ
  sc : ℤ
  unit : Bool
  wins : List (ℤ × ℤ × ℤ)          -- (dilation j, a8, b8)
  lists : List (ℕ × List (ℤ × ℤ))  -- (f, entries (j, kappa))

/-- witness: validity facets `val`, sandwich data `lows`, `ups`, `jf` (kind 0), the pair facets are
`up_b - low_a - jf` (diagonal skipped when `jz`). -/
structure Wit where
  val : List Row
  lows : List Row
  ups : List Row
  jf : Row
  jz : Bool

def pr (nv : ℕ) (a b jf : Row) : Row := mk nv fun t => cf b t - cf a t - cf jf t

def pairsOf (nv : ℕ) (w : Wit) : List Row :=
  (List.range w.lows.length).flatMap fun ia =>
    (List.range w.ups.length).filterMap fun ib =>
      if ia = ib ∧ w.jz then none else some (pr nv (w.lows.getD ia []) (w.ups.getD ib []) w.jf)

def Wit.fs (nv : ℕ) (w : Wit) : List Row := w.val ++ pairsOf nv w

lemma mem_pairsOf (nv : ℕ) (w : Wit) (f : Row) (hf : f ∈ pairsOf nv w) :
    ∃ a ∈ w.lows, ∃ b ∈ w.ups, f = pr nv a b w.jf := by
  unfold pairsOf at hf
  simp only [List.mem_flatMap, List.mem_filterMap, List.mem_range] at hf
  obtain ⟨ia, hia, ib, hib, h⟩ := hf
  by_cases hc : ia = ib ∧ w.jz = true
  · rw [if_pos hc] at h; simp at h
  · rw [if_neg hc] at h
    simp only [Option.some.injEq] at h
    refine ⟨w.lows.getD ia [], ?_, w.ups.getD ib [], ?_, h.symm⟩
    · rw [List.getD_eq_getElem _ _ hia]; exact List.getElem_mem hia
    · rw [List.getD_eq_getElem _ _ hib]; exact List.getElem_mem hib

def rhoI (i : ℕ) : ℕ := i - 1
def yvI (n i : ℕ) : ℕ := n + i - 2

/-- kind 0 witness: `bid`, `k` slowest transported runners, window index `w`, signed shifts `ms` (length `k`) -/
def k0 (H : Hdr) (bid k w : ℕ) (ms : List ℤ) : Option Wit :=
  match H.wins[w]? with
  | none => none
  | some (j, a8, b8) =>
    let nv := H.nv
    let sc := H.sc
    let gs : List ℕ := (List.range (H.n - 1 - k)).map (· + (k + 2))
    let tr : List ℕ := (List.range k).map (· + 2)
    let jfval : Row × List Row :=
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
    let jf := jfval.1
    let val := jfval.2
    let lows := ent nv [(0, a8)] :: (tr.zip ms).map fun p =>
      ent nv ([(rhoI p.1, sc * p.2 + 1)] ++ (if H.unit then [] else [(yvI H.n p.1, -sc * j)]))
    let ups := ent nv [(0, b8)] :: (tr.zip ms).map fun p =>
      ent nv ([(rhoI p.1, sc * p.2 + sc - 1)] ++ (if H.unit then [] else [(yvI H.n p.1, -sc * j)]))
    some { val := val, lows := lows, ups := ups, jf := jf, jz := jf.all (· == 0) }

/-- per cluster entry: (dilation, row) lists for the lower and upper forms -/
def k2Ent (H : Hdr) (k c : ℕ) (je kap a8 b8 : ℤ) (msq : List ℤ) : List (ℤ × Row) × List (ℤ × Row) :=
  let nv := H.nv
  let sc := H.sc
  let tr : List ℕ := (List.range k).map (· + 2)
  ((je, ent nv [(0, a8), (rhoI c, -(sc * kap + 1))]) ::
      (tr.zip msq).map fun p =>
        (je, ent nv ([(rhoI p.1, sc * p.2 + 1)] ++ (if H.unit then [] else [(yvI H.n p.1, -sc * je)]) ++
          [(rhoI c, -(sc * kap + 1))])),
   (je, ent nv [(0, b8), (rhoI c, -(sc * kap + sc - 1))]) ::
      (tr.zip msq).map fun p =>
        (je, ent nv ([(rhoI p.1, sc * p.2 + sc - 1)] ++ (if H.unit then [] else [(yvI H.n p.1, -sc * je)]) ++
          [(rhoI c, -(sc * kap + sc - 1))])))

def k2Aux (H : Hdr) (k c : ℕ) : List (ℤ × ℤ) → List ℕ → List ℤ → Option (List (ℤ × Row) × List (ℤ × Row))
  | [], _, _ => some ([], [])
  | (je, kap) :: es, w :: ws, ms =>
    match H.wins[w]? with
    | none => none
    | some (jw, a8, b8) =>
      if !H.unit && jw != je then none else
      match k2Aux H k c es ws (ms.drop k) with
      | none => none
      | some (l2, u2) =>
        match k2Ent H k c je kap a8 b8 (ms.take k) with
        | (l1, u1) => some (l1 ++ l2, u1 ++ u2)
  | _ :: _, [], _ => none

/-- kind 2 (cluster list `lid`, window indices `ws`, shifts `ms`: `e * k` of them) -/
def k2 (H : Hdr) (lid : ℕ) (ws : List ℕ) (ms : List ℤ) : Option Wit :=
  match H.lists[lid]? with
  | none => none
  | some (f, es) =>
    let k := H.n - 1 - f
    let c := k + 2
    match k2Aux H k c es ws ms with
    | none => none
    | some (los, ups) =>
      some { val := ups.flatMap fun u => los.map fun l =>
                mk H.nv fun t => l.1 * cf u.2 t - u.1 * cf l.2 t - (if t = rhoI c then H.sc * u.1 * l.1 else 0)
             lows := [], ups := [], jf := [], jz := false }

/-! ### token readers -/

def readSigned : ℕ → List ℕ → Option (List ℤ × List ℕ)
  | 0, ts => some ([], ts)
  | n + 1, u :: ts =>
    match readSigned n ts with
    | none => none
    | some (r, ts') => some (zz u :: r, ts')
  | _ + 1, [] => none

def readNats : ℕ → List ℕ → Option (List ℕ × List ℕ)
  | 0, ts => some ([], ts)
  | n + 1, u :: ts =>
    match readNats n ts with
    | none => none
    | some (r, ts') => some (u :: r, ts')
  | _ + 1, [] => none

def readWit (H : Hdr) : List ℕ → Option (Wit × List ℕ)
  | [] => none
  | kind :: ts =>
    if kind = 0 then
      match ts with
      | bid :: k :: w :: ts' =>
        match readSigned k ts' with
        | none => none
        | some (ms, ts'') =>
          match k0 H bid k w ms with
          | none => none
          | some wt => some (wt, ts'')
      | _ => none
    else if kind = 2 then
      match ts with
      | lid :: ts' =>
        match H.lists[lid]? with
        | none => none
        | some (f, es) =>
          match readNats es.length ts' with
          | none => none
          | some (ws, ts'') =>
            match readSigned (es.length * (H.n - 1 - f)) ts'' with
            | none => none
            | some (ms, ts3) =>
              match k2 H lid ws ms with
              | none => none
              | some wt => some (wt, ts3)
      | _ => none
    else none

/-! ### fast certificate check (kernel-friendly vector form of `fkOK`) -/

/-- the row `-1` (constant) as a full-length row -/
def emptyRow (nv : ℕ) : Row := mk nv fun t => if t = 0 then -1 else 0

lemma eval_emptyRow (nv : ℕ) (x : ℕ → ℝ) : evalRow nv (emptyRow nv) x = -1 := by
  rw [emptyRow, eval_mk]
  unfold lin
  simp

def axpyStep (m : ℤ) (r acc : List ℤ) : List ℤ := List.zipWith (fun a b => a - m * b) acc r

def accOf (rows : List (List ℤ)) (mu : List (ℕ × ℤ)) (acc0 : List ℤ) : List ℤ :=
  mu.foldl (fun acc p => axpyStep p.2 (rows.getD p.1 []) acc) acc0

def tailChk : List ℤ → Bool
  | [] => false
  | e0 :: es => decide (0 ≤ e0 + (es.map fun x => min x 0).sum)

/-- vector form of `fkOK`: `e = d g - Σ μ_i r_i` is accumulated as a list, rows must have length `nv + 1` -/
def fkFast (nv : ℕ) (rows : List (List ℤ)) (g : List ℤ) (d : ℤ) (mu : List (ℕ × ℤ)) : Bool :=
  decide (0 < d) && (g.length == nv + 1) &&
  mu.all (fun p => decide (0 ≤ p.2) && decide (p.1 < rows.length) && ((rows.getD p.1 []).length == nv + 1)) &&
  tailChk (accOf rows mu (g.map fun x => d * x))

lemma cf_cons_zero (a : ℤ) (l : List ℤ) : cf (a :: l) 0 = a := by simp [cf]
lemma cf_cons_succ (a : ℤ) (l : List ℤ) (v : ℕ) : cf (a :: l) (v + 1) = cf l v := by simp [cf]
lemma cf_nil (v : ℕ) : cf [] v = 0 := by simp [cf]

lemma cf_zipWith (m : ℤ) : ∀ (acc r : List ℤ), acc.length = r.length → ∀ v,
    cf (List.zipWith (fun a b => a - m * b) acc r) v = cf acc v - m * cf r v := by
  intro acc
  induction acc with
  | nil =>
    intro r hr v
    cases r with
    | nil => simp [cf_nil]
    | cons b bs => simp at hr
  | cons a as ih =>
    intro r hr v
    cases r with
    | nil => simp at hr
    | cons b bs =>
      simp only [List.length_cons, Nat.succ.injEq] at hr
      cases v with
      | zero => simp [cf_cons_zero]
      | succ v =>
        simp only [List.zipWith_cons_cons, cf_cons_succ]
        exact ih bs hr v

lemma length_axpy (m : ℤ) (r acc : List ℤ) (h : acc.length = r.length) : (axpyStep m r acc).length = acc.length := by
  simp [axpyStep, h]

lemma accOf_spec (nv : ℕ) (rows : List (List ℤ)) : ∀ (mu : List (ℕ × ℤ)) (acc0 : List ℤ),
    acc0.length = nv + 1 → (∀ p ∈ mu, (rows.getD p.1 []).length = nv + 1) →
    (accOf rows mu acc0).length = nv + 1 ∧ ∀ v, cf (accOf rows mu acc0) v = cf acc0 v - comb rows mu v := by
  intro mu
  induction mu with
  | nil => intro acc0 h _; simp [accOf, comb]; exact h
  | cons p ps ih =>
    intro acc0 h hm
    have hp := hm p (List.mem_cons_self)
    have h1 : (axpyStep p.2 (rows.getD p.1 []) acc0).length = nv + 1 := by
      rw [length_axpy _ _ _ (by rw [h, hp])]; exact h
    obtain ⟨hl, hv⟩ := ih (axpyStep p.2 (rows.getD p.1 []) acc0) h1 (fun q hq => hm q (List.mem_cons_of_mem _ hq))
    refine ⟨?_, ?_⟩
    · simpa [accOf] using hl
    · intro v
      have : accOf rows (p :: ps) acc0 = accOf rows ps (axpyStep p.2 (rows.getD p.1 []) acc0) := by simp [accOf]
      rw [this, hv v, axpyStep, cf_zipWith _ _ _ (by rw [h, hp])]
      simp [comb]
      ring

lemma sum_range_getD (es : List ℤ) : ∑ v ∈ Finset.range es.length, min (es.getD v 0) 0 = (es.map fun x => min x 0).sum := by
  induction es with
  | nil => simp
  | cons a as ih =>
    rw [List.length_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero, List.map_cons, List.sum_cons]
    rw [ih]; ring

lemma cf_map_mul (d : ℤ) (g : List ℤ) (v : ℕ) : cf (g.map fun x => d * x) v = d * cf g v := by
  induction g generalizing v with
  | nil => simp [cf_nil]
  | cons a as ih =>
    cases v with
    | zero => simp [cf_cons_zero]
    | succ v => simp only [List.map_cons, cf_cons_succ]; exact ih v

theorem fkFast_imp (nv : ℕ) (rows : List (List ℤ)) (g : List ℤ) (d : ℤ) (mu : List (ℕ × ℤ))
    (h : fkFast nv rows g d mu = true) : fkOK nv rows g d mu = true := by
  unfold fkFast at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨hd, hg⟩, hmu⟩, hchk⟩ := h
  have hmu' : ∀ p ∈ mu, (rows.getD p.1 []).length = nv + 1 := fun p hp => (hmu p hp).2
  obtain ⟨hl, hv⟩ := accOf_spec nv rows mu (g.map fun x => d * x) (by simp [hg]) hmu'
  unfold fkOK
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨hd, fun p hp => ⟨(hmu p hp).1.1, (hmu p hp).1.2⟩⟩, ?_⟩
  -- the final inequality
  have hacc_cf : ∀ v, cf (accOf rows mu (g.map fun x => d * x)) v = d * cf g v - comb rows mu v := by
    intro v; rw [hv v, cf_map_mul]
  unfold tailChk at hchk
  cases hA : accOf rows mu (g.map fun x => d * x) with
  | nil => rw [hA] at hl; simp at hl
  | cons e0 es =>
    rw [hA] at hchk hl hacc_cf
    dsimp only at hchk
    simp only [decide_eq_true_eq] at hchk
    have hes : es.length = nv := by simpa using hl
    have key0 : d * cf g 0 - comb rows mu 0 = e0 := by rw [← hacc_cf 0, cf_cons_zero]
    have keyv : ∀ v, d * cf g (v + 1) - comb rows mu (v + 1) = es.getD v 0 := fun v => by
      rw [← hacc_cf (v + 1), cf_cons_succ]; rfl
    simp only [key0, keyv]
    rw [← hes, sum_range_getD]
    exact hchk

theorem fkFast_sound (nv : ℕ) (rows : List (List ℤ)) (g : List ℤ) (d : ℤ) (mu : List (ℕ × ℤ))
    (h : fkFast nv rows g d mu = true) :
    ∀ x : ℕ → ℝ, (∀ v, 0 ≤ x v ∧ x v ≤ 1) → (∀ r ∈ rows, 0 ≤ evalRow nv r x) → 0 ≤ evalRow nv g x :=
  fkOK_sound nv rows g d mu (fkFast_imp nv rows g d mu h)

/-! ### certificates -/

def readMu : ℕ → List ℕ → Option (List (ℕ × ℤ) × List ℕ)
  | 0, ts => some ([], ts)
  | n + 1, i :: m :: ts =>
    match readMu n ts with
    | none => none
    | some (r, ts') => some ((i, (m : ℤ)) :: r, ts')
  | _ + 1, _ => none

/-- certificate `c d n (i m)*n`: `c = 1` proves `g >= 0`, `c = 2` proves the cell empty (`-1 >= 0`) -/
def readCert (nv : ℕ) (rows : List Row) (g : Row) : List ℕ → Option (List ℕ)
  | c :: d :: n :: ts =>
    match readMu n ts with
    | none => none
    | some (mu, ts') =>
      if (if c = 1 then fkFast nv rows g (d : ℤ) mu else if c = 2 then fkFast nv rows (emptyRow nv) (d : ℤ) mu else false)
      then some ts' else none
  | _ => none

def Box (x : ℕ → ℝ) : Prop := ∀ v, 0 ≤ x v ∧ x v ≤ 1
def Cell (nv : ℕ) (rows : List Row) (x : ℕ → ℝ) : Prop := ∀ r ∈ rows, 0 ≤ evalRow nv r x

theorem readCert_sound (nv : ℕ) (rows : List Row) (g : Row) (ts ts' : List ℕ)
    (h : readCert nv rows g ts = some ts') : ∀ x, Box x → Cell nv rows x → 0 ≤ evalRow nv g x := by
  intro x hx hc
  rcases ts with _ | ⟨c, _ | ⟨d, _ | ⟨n, ts⟩⟩⟩
  · simp [readCert] at h
  · simp [readCert] at h
  · simp [readCert] at h
  · simp only [readCert] at h
    cases hmu : readMu n ts with
    | none => simp [hmu] at h
    | some p =>
      obtain ⟨mu, ts1⟩ := p
      simp only [hmu] at h
      have key : (if c = 1 then fkFast nv rows g (d : ℤ) mu else if c = 2 then fkFast nv rows (emptyRow nv) (d : ℤ) mu else false) = true := by
        by_contra hne
        rw [if_neg hne] at h
        simp at h
      by_cases h1 : c = 1
      · rw [if_pos h1] at key
        exact fkFast_sound nv rows g _ mu key x hx hc
      · rw [if_neg h1] at key
        by_cases h2 : c = 2
        · rw [if_pos h2] at key
          have := fkFast_sound nv rows (emptyRow nv) _ mu key x hx hc
          rw [eval_emptyRow] at this
          exact absurd this (by norm_num)
        · rw [if_neg h2] at key
          exact absurd key (by simp)

def readCerts (nv : ℕ) (rows : List Row) : List Row → List ℕ → Option (List ℕ)
  | [], ts => some ts
  | g :: gs, ts =>
    match readCert nv rows g ts with
    | none => none
    | some ts' => readCerts nv rows gs ts'

theorem readCerts_sound (nv : ℕ) (rows : List Row) (gs : List Row) (ts ts' : List ℕ)
    (h : readCerts nv rows gs ts = some ts') : ∀ x, Box x → Cell nv rows x → ∀ g ∈ gs, 0 ≤ evalRow nv g x := by
  induction gs generalizing ts with
  | nil => intro x _ _ g hg; simp at hg
  | cons g gs ih =>
    intro x hx hc g' hg'
    unfold readCerts at h
    split at h
    · exact absurd h (by simp)
    · rename_i ts1 hr
      rcases List.mem_cons.1 hg' with rfl | hm
      · exact readCert_sound nv rows _ ts ts1 hr x hx hc
      · exact ih ts1 h x hx hc g' hm

/-- leaf: every facet with index in `[i, i+n)` that was not cut is proven -/
def leafAux (nv : ℕ) (rows fs : List Row) (cuts : List ℕ) : ℕ → ℕ → List ℕ → Option (List ℕ)
  | _, 0, ts => some ts
  | i, n + 1, ts =>
    if cuts.contains i then leafAux nv rows fs cuts (i + 1) n ts
    else
      match readCert nv rows (fs.getD i []) ts with
      | none => none
      | some ts' => leafAux nv rows fs cuts (i + 1) n ts'

theorem leafAux_sound (nv : ℕ) (rows fs : List Row) (cuts : List ℕ)
    (hc : ∀ j ∈ cuts, ∀ x, Box x → Cell nv rows x → 0 ≤ evalRow nv (fs.getD j []) x) :
    ∀ (n i : ℕ) (ts ts' : List ℕ), leafAux nv rows fs cuts i n ts = some ts' →
      ∀ x, Box x → Cell nv rows x → ∀ j, i ≤ j → j < i + n → 0 ≤ evalRow nv (fs.getD j []) x := by
  intro n
  induction n with
  | zero => intro i ts ts' _ x _ _ j h1 h2; omega
  | succ n ih =>
    intro i ts ts' h x hx hcell j h1 h2
    unfold leafAux at h
    split at h
    · rename_i hct
      have hmem : i ∈ cuts := List.contains_iff_mem.1 hct
      rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
      · exact hc i hmem x hx hcell
      · exact ih (i + 1) ts ts' h x hx hcell j hlt (by omega)
    · rename_i hct
      split at h
      · exact absurd h (by simp)
      · rename_i ts1 hr
        rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
        · exact readCert_sound nv rows _ ts ts1 hr x hx hcell
        · exact ih (i + 1) ts1 ts' h x hx hcell j hlt (by omega)

/-- sandwich leaf (kind 0): affine `T`, certificates `T - low_a >= 0`, `up_b - jf - T >= 0`, then the validity facets -/
def swLeaf (nv : ℕ) (rows : List Row) (w : Wit) (fs : List Row) (cuts : List ℕ) (ts : List ℕ) : Option (List ℕ) :=
  match readSigned (nv + 1) ts with
  | none => none
  | some (tz, ts1) =>
    match readCerts nv rows (w.lows.map fun a => rsub nv tz a) ts1 with
    | none => none
    | some ts2 =>
      match readCerts nv rows (w.ups.map fun b => rsub nv (rsub nv b w.jf) tz) ts2 with
      | none => none
      | some ts3 => leafAux nv rows fs cuts 0 w.val.length ts3

theorem swLeaf_sound (nv : ℕ) (rows : List Row) (w : Wit) (cuts : List ℕ) (ts ts' : List ℕ)
    (hc : ∀ j ∈ cuts, ∀ x, Box x → Cell nv rows x → 0 ≤ evalRow nv ((w.fs nv).getD j []) x)
    (h : swLeaf nv rows w (w.fs nv) cuts ts = some ts') :
    ∀ x, Box x → Cell nv rows x → ∀ f ∈ w.fs nv, 0 ≤ evalRow nv f x := by
  intro x hx hcell f hf
  unfold swLeaf at h
  split at h
  · exact absurd h (by simp)
  · rename_i tz ts1 h1
    split at h
    · exact absurd h (by simp)
    · rename_i ts2 h2
      split at h
      · exact absurd h (by simp)
      · rename_i ts3 h3
        have hL := readCerts_sound nv rows _ _ _ h2 x hx hcell
        have hU := readCerts_sound nv rows _ _ _ h3 x hx hcell
        have hV := leafAux_sound nv rows (w.fs nv) cuts hc w.val.length 0 ts3 ts' h x hx hcell
        unfold Wit.fs at hf
        rcases List.mem_append.1 hf with hv | hp
        · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hv
          have := hV j (Nat.zero_le _) (by simpa using hj)
          have e : (w.val ++ pairsOf nv w).getD j [] = w.val[j] := by
            rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left hj]
          rw [Wit.fs, e] at this
          exact this
        · obtain ⟨a, ha, b, hb, rfl⟩ := mem_pairsOf nv w f hp
          have e : evalRow nv (pr nv a b w.jf) x = evalRow nv b x - evalRow nv a x - evalRow nv w.jf x := by
            rw [pr, eval_mk]
            have e1 := lin_sub nv (fun t => cf b t - cf a t) (cf w.jf) x
            have e2 := lin_sub nv (cf b) (cf a) x
            rw [e1, e2]
            rfl
          have hl : ∀ q ∈ w.lows.map (fun a => evalRow nv a x), q ≤ evalRow nv tz x := by
            intro q hq
            obtain ⟨a', ha', rfl⟩ := List.mem_map.1 hq
            have := hL (rsub nv tz a') (List.mem_map.2 ⟨a', ha', rfl⟩)
            rw [eval_rsub] at this; linarith
          have hu : ∀ q ∈ w.ups.map (fun b => evalRow nv b x - evalRow nv w.jf x), evalRow nv tz x ≤ q := by
            intro q hq
            obtain ⟨b', hb', rfl⟩ := List.mem_map.1 hq
            have := hU (rsub nv (rsub nv b' w.jf) tz) (List.mem_map.2 ⟨b', hb', rfl⟩)
            rw [eval_rsub, eval_rsub] at this; linarith
          have hs := sandwich_pairs _ _ _ hl hu (evalRow nv a x) (List.mem_map_of_mem ha)
            (evalRow nv b x - evalRow nv w.jf x) (List.mem_map_of_mem hb)
          rw [e]
          linarith

/-! ### the walker -/

inductive Out
  | leaf (fs : List Row)
  | degen (r : Row)
  | hole (cell : List Row) (id : ℕ)

def OutHolds (nv : ℕ) (o : Out) (x : ℕ → ℝ) : Prop :=
  match o with
  | .leaf fs => ∀ f ∈ fs, 0 ≤ evalRow nv f x
  | .degen r => evalRow nv r x = 0
  | .hole cell _ => Cell nv cell x

def Sem (nv : ℕ) (rows : List Row) (os : List Out) : Prop :=
  ∀ x : ℕ → ℝ, Box x → Cell nv rows x → ∃ o ∈ os, OutHolds nv o x

mutual
def walk (H : Hdr) : ℕ → List ℕ → List Row → Option (List ℕ × List Out)
  | 0, _, _ => none
  | _ + 1, [], _ => none
  | fuel + 1, t :: ts, rows =>
    if t = 4 then
      match ts with
      | id :: ts' => some (ts', [Out.hole rows id])
      | [] => none
    else if t = 1 then
      match readWit H ts with
      | none => none
      | some (w, ts') => loop H fuel w (w.fs H.nv) rows [] none ts'
    else none

def loop (H : Hdr) : ℕ → Wit → List Row → List Row → List ℕ → Option (List Row × Row) → List ℕ →
    Option (List ℕ × List Out)
  | 0, _, _, _, _, _, _ => none
  | _ + 1, _, _, _, _, _, [] => none
  | fuel + 1, w, fs, rows, cuts, last, t :: ts =>
    if t = 2 then
      match ts with
      | idx :: ts' =>
        if idx < fs.length then
          match walk H fuel ts' (rows ++ [rneg H.nv (fs.getD idx [])]) with
          | none => none
          | some (ts'', o1) =>
            match loop H fuel w fs (rows ++ [fs.getD idx []]) (idx :: cuts) (some (rows, fs.getD idx [])) ts'' with
            | none => none
            | some (ts3, o2) => some (ts3, o1 ++ o2)
        else none
      | [] => none
    else if t = 11 then
      match ts with
      | idx :: e :: ts' =>
        if idx < fs.length then
          match walk H fuel ts' (rows ++ [rneg H.nv (rshift H.nv (fs.getD idx []) e)]) with
          | none => none
          | some (ts'', o1) =>
            match loop H fuel w fs (rows ++ [rshift H.nv (fs.getD idx []) e]) (idx :: cuts)
                (some (rows, rshift H.nv (fs.getD idx []) e)) ts'' with
            | none => none
            | some (ts3, o2) => some (ts3, o1 ++ o2)
        else none
      | _ => none
    else if t = 5 then
      match ts with
      | idx :: ts' =>
        if idx < fs.length then
          match readCert H.nv rows (fs.getD idx []) ts' with
          | none => none
          | some ts'' => loop H fuel w fs (rows ++ [fs.getD idx []]) (idx :: cuts) (some (rows, fs.getD idx [])) ts''
        else none
      | [] => none
    else if t = 3 then
      match ts with
      | flag :: ts' =>
        if flag = 0 then
          match leafAux H.nv rows fs cuts 0 fs.length ts' with
          | none => none
          | some ts'' => some (ts'', [Out.leaf fs])
        else if flag = 1 then
          match last with
          | none => none
          | some (rb, l) =>
            match readCert H.nv rb (rneg H.nv l) ts' with
            | none => none
            | some ts'' => some (ts'', [Out.degen l])
        else if flag = 2 then walk H fuel ts' rows
        else if flag = 3 then
          match swLeaf H.nv rows w fs cuts ts' with
          | none => none
          | some ts'' => some (ts'', [Out.leaf fs])
        else none
      | [] => none
    else none
end

/-! ### soundness -/

lemma cell_append (nv : ℕ) (rows : List Row) (r : Row) (x : ℕ → ℝ) :
    Cell nv (rows ++ [r]) x ↔ Cell nv rows x ∧ 0 ≤ evalRow nv r x := by
  unfold Cell
  constructor
  · intro h
    exact ⟨fun q hq => h q (List.mem_append_left _ hq), h r (by simp)⟩
  · rintro ⟨h1, h2⟩ q hq
    rcases List.mem_append.1 hq with h | h
    · exact h1 q h
    · simp at h; subst h; exact h2

theorem sem_split (nv : ℕ) (rows : List Row) (hr : Row) (o1 o2 : List Out)
    (h1 : Sem nv (rows ++ [rneg nv hr]) o1) (h2 : Sem nv (rows ++ [hr]) o2) : Sem nv rows (o1 ++ o2) := by
  intro x hx hc
  by_cases hge : 0 ≤ evalRow nv hr x
  · obtain ⟨o, ho, hh⟩ := h2 x hx ((cell_append nv rows hr x).2 ⟨hc, hge⟩)
    exact ⟨o, List.mem_append_right _ ho, hh⟩
  · have hlt : evalRow nv hr x < 0 := not_le.1 hge
    have : 0 ≤ evalRow nv (rneg nv hr) x := by rw [eval_rneg]; linarith
    obtain ⟨o, ho, hh⟩ := h1 x hx ((cell_append nv rows _ x).2 ⟨hc, this⟩)
    exact ⟨o, List.mem_append_left _ ho, hh⟩

theorem walk_loop_sound (H : Hdr) (fuel : ℕ) :
    (∀ ts rows ts' os, walk H fuel ts rows = some (ts', os) → Sem H.nv rows os) ∧
    (∀ w fs rows cuts last ts ts' os, fs = w.fs H.nv →
      (∀ j ∈ cuts, ∀ x, Box x → Cell H.nv rows x → 0 ≤ evalRow H.nv (fs.getD j []) x) →
      (∀ rb l, last = some (rb, l) → rows = rb ++ [l]) →
      loop H fuel w fs rows cuts last ts = some (ts', os) → Sem H.nv rows os) := by
  induction fuel with
  | zero =>
    refine ⟨?_, ?_⟩
    · intro ts rows ts' os h; simp [walk] at h
    · intro w fs rows cuts last ts ts' os _ _ _ h; simp [loop] at h
  | succ fuel ih =>
    obtain ⟨ihw, ihl⟩ := ih
    refine ⟨?_, ?_⟩
    · intro ts rows ts' os h
      cases ts with
      | nil => simp [walk] at h
      | cons t ts =>
        simp only [walk] at h
        split at h
        · rename_i ht4
          split at h
          · rename_i id ts1
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨-, rfl⟩ := h
            intro x hx hc
            exact ⟨Out.hole rows id, by simp, hc⟩
          · exact absurd h (by simp)
        · split at h
          · rename_i ht1
            split at h
            · exact absurd h (by simp)
            · rename_i w ts1 hw
              exact ihl w _ rows [] none ts1 ts' os rfl (by simp) (by simp) h
          · exact absurd h (by simp)
    · intro w fs rows cuts last ts ts' os hfs hc hl h
      cases ts with
      | nil => simp [loop] at h
      | cons t ts =>
        simp only [loop] at h
        split at h
        · -- t = 2
          rename_i ht2
          split at h
          · rename_i idx ts1
            split at h
            · rename_i hidx
              split at h
              · exact absurd h (by simp)
              · rename_i ts2 o1 hch
                split at h
                · exact absurd h (by simp)
                · rename_i ts3 o2 hcont
                  simp only [Option.some.injEq, Prod.mk.injEq] at h
                  obtain ⟨-, rfl⟩ := h
                  have hs1 := ihw _ _ _ _ hch
                  have hs2 := ihl w fs _ (idx :: cuts) (some (rows, fs.getD idx [])) ts2 ts3 o2 hfs ?_ ?_ hcont
                  · exact sem_split _ rows _ _ _ hs1 hs2
                  · intro j hj x hx hcell
                    rcases List.mem_cons.1 hj with rfl | hj'
                    · exact ((cell_append _ _ _ x).1 hcell).2
                    · exact hc j hj' x hx ((cell_append _ _ _ x).1 hcell).1
                  · intro rb l hrl; simp at hrl; obtain ⟨rfl, rfl⟩ := hrl; rfl
            · exact absurd h (by simp)
          · exact absurd h (by simp)
        · split at h
          · -- t = 11
            rename_i ht11
            split at h
            · rename_i idx e ts1
              split at h
              · rename_i hidx
                split at h
                · exact absurd h (by simp)
                · rename_i ts2 o1 hch
                  split at h
                  · exact absurd h (by simp)
                  · rename_i ts3 o2 hcont
                    simp only [Option.some.injEq, Prod.mk.injEq] at h
                    obtain ⟨-, rfl⟩ := h
                    have hs1 := ihw _ _ _ _ hch
                    have hs2 := ihl w fs _ (idx :: cuts) (some (rows, rshift H.nv (fs.getD idx []) e)) ts2 ts3 o2 hfs ?_ ?_ hcont
                    · exact sem_split _ rows _ _ _ hs1 hs2
                    · intro j hj x hx hcell
                      rcases List.mem_cons.1 hj with rfl | hj'
                      · have := ((cell_append _ _ _ x).1 hcell).2
                        rw [eval_rshift] at this
                        have he : (0 : ℝ) ≤ e := Nat.cast_nonneg e
                        linarith
                      · exact hc j hj' x hx ((cell_append _ _ _ x).1 hcell).1
                    · intro rb l hrl; simp at hrl; obtain ⟨rfl, rfl⟩ := hrl; rfl
              · exact absurd h (by simp)
            · exact absurd h (by simp)
          · split at h
            · -- t = 5
              rename_i ht5
              split at h
              · rename_i idx ts1
                split at h
                · rename_i hidx
                  split at h
                  · exact absurd h (by simp)
                  · rename_i ts2 hcert
                    have hcs := readCert_sound _ _ _ _ _ hcert
                    have hs2 := ihl w fs _ (idx :: cuts) (some (rows, fs.getD idx [])) ts2 ts' os hfs ?_ ?_ h
                    · intro x hx hc'
                      exact hs2 x hx ((cell_append _ _ _ x).2 ⟨hc', hcs x hx hc'⟩)
                    · intro j hj x hx hcell
                      rcases List.mem_cons.1 hj with rfl | hj'
                      · exact ((cell_append _ _ _ x).1 hcell).2
                      · exact hc j hj' x hx ((cell_append _ _ _ x).1 hcell).1
                    · intro rb l hrl; simp at hrl; obtain ⟨rfl, rfl⟩ := hrl; rfl
                · exact absurd h (by simp)
              · exact absurd h (by simp)
            · split at h
              · -- t = 3
                rename_i ht3
                split at h
                · rename_i flag ts1
                  split at h
                  · -- flag 0
                    split at h
                    · exact absurd h (by simp)
                    · rename_i ts2 hleaf
                      simp only [Option.some.injEq, Prod.mk.injEq] at h
                      obtain ⟨-, rfl⟩ := h
                      intro x hx hcell
                      refine ⟨Out.leaf fs, by simp, ?_⟩
                      intro f hf
                      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hf
                      have := leafAux_sound _ rows fs cuts hc fs.length 0 ts1 ts2 hleaf x hx hcell j (Nat.zero_le _) (by simpa using hj)
                      rw [List.getD_eq_getElem _ _ hj] at this
                      exact this
                  · split at h
                    · -- flag 1
                      split at h
                      · exact absurd h (by simp)
                      · rename_i rb l
                        split at h
                        · exact absurd h (by simp)
                        · rename_i ts2 hcert
                          simp only [Option.some.injEq, Prod.mk.injEq] at h
                          obtain ⟨-, rfl⟩ := h
                          intro x hx hcell
                          refine ⟨Out.degen l, by simp, ?_⟩
                          have hrl := hl rb l rfl
                          subst hrl
                          have hc2 := (cell_append _ _ _ x).1 hcell
                          have h1 := readCert_sound _ _ _ _ _ hcert x hx hc2.1
                          rw [eval_rneg] at h1
                          have h2 := hc2.2
                          show evalRow H.nv l x = 0
                          linarith
                    · split at h
                      · -- flag 2
                        exact ihw _ _ _ _ h
                      · split at h
                        · -- flag 3
                          split at h
                          · exact absurd h (by simp)
                          · rename_i ts2 hsw
                            simp only [Option.some.injEq, Prod.mk.injEq] at h
                            obtain ⟨-, rfl⟩ := h
                            intro x hx hcell
                            refine ⟨Out.leaf fs, by simp, ?_⟩
                            subst hfs
                            exact swLeaf_sound _ rows w cuts ts1 ts2 hc hsw x hx hcell
                        · exact absurd h (by simp)
                · exact absurd h (by simp)
              · exact absurd h (by simp)

def runChunk (H : Hdr) (fuel : ℕ) (toks : List ℕ) (rows : List Row) : Option (List Out) :=
  match walk H fuel toks rows with
  | some ([], os) => some os
  | _ => none

theorem runChunk_sound (H : Hdr) (fuel : ℕ) (toks : List ℕ) (rows : List Row) (os : List Out)
    (h : runChunk H fuel toks rows = some os) : Sem H.nv rows os := by
  unfold runChunk at h
  split at h
  · rename_i os' hw
    simp only [Option.some.injEq] at h
    subst h
    exact (walk_loop_sound H fuel).1 toks rows [] os' hw
  · exact absurd h (by simp)

end Delta5.N7acc

#print axioms Delta5.N7acc.runChunk_sound
