import Mathlib
import LRSpectrumFull.Delta5.N7.M1.M1A
import LRSpectrumFull.RiffordN6.Rules

/-!
# N7.M1.M1B: kind 0 leaves (Lemma P, Lemma M, nested cascade) (LEAN_M1, 2026-12-27, Sonnet 5.5)

NOT COMPILED.  Port of `leaf0_sound` (K5/St9/SoundC9) to the WLeaf row representation (`k0`, `Wit`, `evalRow`).
Main theorem `k0_goal`: a kind-0 witness read by the guarded reader, all of whose facets are `>= 0` at a point of the
domain, gives `GoodW`.  Uses `RiffordN6.lemma_P`, `RiffordN6.jump_M`, `RiffordN6.jump_cascade` (all proved, level-free or 1/9).
-/

open CoveringAtInfinity Set

namespace Delta5.N7acc.M1
open Delta5.N7acc
open RiffordN6 (lowP upP diag_P lemma_P jump_M jump_cascade)
open RiffordN5 (casc cascValid casc_nonneg)

/-! ## small list lemmas -/

theorem zip_map_same {α β γ : Type _} (f : α → β) (g : α → γ) :
    ∀ l : List α, (l.map f).zip (l.map g) = l.map (fun a => (f a, g a)) := by
  intro l
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

theorem sum_range_map (F : ℕ → ℝ) : ∀ m : ℕ, ((List.range m).map F).sum = ∑ q ∈ Finset.range m, F q := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
    simp

theorem getD_zipmap {α β γ : Type _} (f : α × β → γ) (d : γ) :
    ∀ (l : List α) (m : List β) (t : ℕ) (a : α) (b : β), l[t]? = some a → m[t]? = some b →
      ((l.zip m).map f).getD t d = f (a, b) := by
  intro l
  induction l with
  | nil => intro m t a b ha; simp at ha
  | cons a0 l ih =>
    intro m t a b ha hb
    cases m with
    | nil => simp at hb
    | cons b0 m =>
      cases t with
      | zero =>
        simp at ha hb
        subst ha
        subst hb
        simp
      | succ s =>
        simp only [List.getElem?_cons_succ] at ha hb
        simpa using ih m s a b ha hb

theorem lin2 (nv : ℕ) (a b : ℤ) (f g : ℕ → ℤ) (x : ℕ → ℝ) :
    lin nv (fun t => a * f t + b * g t) x = (a : ℝ) * lin nv f x + (b : ℝ) * lin nv g x := by
  rw [lin_add, lin_smul, lin_smul]

theorem lin_single' (nv q : ℕ) (c : ℤ) (hq : q ≤ nv) (x : ℕ → ℝ) :
    lin nv (fun t => if t = q then c else 0) x = if q = 0 then (c : ℝ) else (c : ℝ) * x (q - 1) := by
  have e : (fun t => if t = q then c else 0) = fun t => if q = t then c else 0 := by
    funext t
    by_cases h : t = q
    · subst h; simp
    · have h' : ¬ q = t := fun e => h e.symm
      simp [h, h']
  rw [e]
  exact lin_single nv q c hq x

theorem ev_nil (nv : ℕ) (x : ℕ → ℝ) : evalRow nv (ent nv []) x = 0 := by
  rw [evalRow_ent nv [] x (by simp)]
  simp

/-! ## the data of kind 0 -/

/-- digit `q` of `bid` in base 4 -/
def dig (bid q : ℕ) : ℕ := (bid / 4 ^ q) % 4

def trk (k : ℕ) : List ℕ := (List.range k).map (· + 2)

/-- skipped runners `k+2 .. n` -/
def gsOf (H : Hdr) (k : ℕ) : List ℕ := (List.range (H.n - 1 - k)).map (· + (k + 2))

def dsOf (H : Hdr) (bid k : ℕ) : List ℤ := (List.range (gsOf H k).length).map fun q => ((dig bid q : ℕ) : ℤ)

def jfBidRow (H : Hdr) (bid k : ℕ) : Row :=
  ent H.nv (((gsOf H k).zip (dsOf H bid k)).map fun p => (rhoI p.1, 2 * p.2))

def valBid (H : Hdr) (bid k : ℕ) : List Row :=
  ((gsOf H k).zip (dsOf H bid k)).map fun p =>
    mk H.nv fun t => (if t = rhoI p.1 then p.2 * H.sc else 0) - cf (jfBidRow H bid k) t

def cascStep (nv : ℕ) (sc : ℤ) (gq : ℕ) (acc : Row × List Row × Bool) : Row × List Row × Bool :=
  (mk nv fun t => 2 * cf acc.1 t + 2 * cf (ent nv [(rhoI gq, 1)]) t,
   if acc.2.2 then acc.2.1 else acc.2.1 ++ [mk nv fun t => - cf acc.1 t + (sc - 2) * cf (ent nv [(rhoI gq, 1)]) t],
   false)

def cascSt (H : Hdr) (k : ℕ) : Row × List Row × Bool :=
  (gsOf H k).foldr (cascStep H.nv H.sc) (ent H.nv [], [], true)

def jfvalOf (H : Hdr) (bid k : ℕ) : Row × List Row :=
  if 0 < bid then (jfBidRow H bid k, valBid H bid k) else ((cascSt H k).1, (cascSt H k).2.1)

def lowT (H : Hdr) (j m : ℤ) (i : ℕ) : Row :=
  ent H.nv ([(rhoI i, H.sc * m + 1)] ++ (if H.unit then [] else [(yvI H.n i, -H.sc * j)]))

def upT (H : Hdr) (j m : ℤ) (i : ℕ) : Row :=
  ent H.nv ([(rhoI i, H.sc * m + H.sc - 1)] ++ (if H.unit then [] else [(yvI H.n i, -H.sc * j)]))

def lowsList (H : Hdr) (j a8 : ℤ) (ms : List ℤ) (k : ℕ) : List Row :=
  ent H.nv [(0, a8)] :: ((trk k).zip ms).map fun p => lowT H j p.2 p.1

def upsList (H : Hdr) (j b8 : ℤ) (ms : List ℤ) (k : ℕ) : List Row :=
  ent H.nv [(0, b8)] :: ((trk k).zip ms).map fun p => upT H j p.2 p.1

/-- the witness built by `k0` for window `(j, a8, b8)` (same terms as in `WLeaf.k0`) -/
def k0Of (H : Hdr) (bid k : ℕ) (j a8 b8 : ℤ) (ms : List ℤ) : Wit :=
  { val := (jfvalOf H bid k).2, lows := lowsList H j a8 ms k, ups := upsList H j b8 ms k,
    jf := (jfvalOf H bid k).1, jz := (jfvalOf H bid k).1.all (· == 0) }

theorem k0_spec (H : Hdr) (bid k w : ℕ) (ms : List ℤ) (wt : Wit) (h : k0 H bid k w ms = some wt) :
    ∃ j a8 b8, H.wins[w]? = some (j, a8, b8) ∧ wt = k0Of H bid k j a8 b8 ms := by
  unfold k0 at h
  cases hw : H.wins[w]? with
  | none => rw [hw] at h; simp at h
  | some v =>
    obtain ⟨j, a8, b8⟩ := v
    rw [hw] at h
    exact ⟨j, a8, b8, rfl, (Option.some.inj h).symm⟩

/-! ## index bookkeeping -/

def optIdx {k : ℕ} : Option (Fin k) → ℕ
  | none => 0
  | some t => t.1 + 1

theorem optIdx_inj {k : ℕ} : ∀ a b : Option (Fin k), optIdx a = optIdx b → a = b
  | none, none, _ => rfl
  | none, some t, h => by simp [optIdx] at h
  | some t, none, h => by simp [optIdx] at h
  | some t, some u, h => by
    simp only [optIdx, Nat.add_right_cancel_iff] at h
    exact congrArg some (Fin.ext h)

/-- row of the lower end `o` -/
def lowRowO (H : Hdr) (j a8 : ℤ) (ms : List ℤ) {k : ℕ} : Option (Fin k) → Row
  | none => ent H.nv [(0, a8)]
  | some t => lowT H j (ms.getD t.1 0) (t.1 + 2)

def upRowO (H : Hdr) (j b8 : ℤ) (ms : List ℤ) {k : ℕ} : Option (Fin k) → Row
  | none => ent H.nv [(0, b8)]
  | some t => upT H j (ms.getD t.1 0) (t.1 + 2)

theorem lowsList_getD (H : Hdr) (j a8 : ℤ) (ms : List ℤ) (k : ℕ) (hms : ms.length = k) (o : Option (Fin k)) :
    (lowsList H j a8 ms k).getD (optIdx o) [] = lowRowO H j a8 ms o := by
  cases o with
  | none => simp [lowsList, optIdx, lowRowO]
  | some t =>
    have ht := t.2
    unfold lowsList
    simp only [optIdx]
    rw [List.getD_cons_succ]
    have ha : (trk k)[t.1]? = some (t.1 + 2) := by simp [trk, ht]
    have hb : ms[t.1]? = some (ms.getD t.1 0) := by
      rw [List.getD_eq_getElem _ _ (by omega)]
      exact List.getElem?_eq_getElem (by omega)
    exact getD_zipmap (fun p => lowT H j p.2 p.1) [] (trk k) ms t.1 (t.1 + 2) (ms.getD t.1 0) ha hb

theorem upsList_getD (H : Hdr) (j b8 : ℤ) (ms : List ℤ) (k : ℕ) (hms : ms.length = k) (o : Option (Fin k)) :
    (upsList H j b8 ms k).getD (optIdx o) [] = upRowO H j b8 ms o := by
  cases o with
  | none => simp [upsList, optIdx, upRowO]
  | some t =>
    have ht := t.2
    unfold upsList
    simp only [optIdx]
    rw [List.getD_cons_succ]
    have ha : (trk k)[t.1]? = some (t.1 + 2) := by simp [trk, ht]
    have hb : ms[t.1]? = some (ms.getD t.1 0) := by
      rw [List.getD_eq_getElem _ _ (by omega)]
      exact List.getElem?_eq_getElem (by omega)
    exact getD_zipmap (fun p => upT H j p.2 p.1) [] (trk k) ms t.1 (t.1 + 2) (ms.getD t.1 0) ha hb

theorem lowsList_length (H : Hdr) (j a8 : ℤ) (ms : List ℤ) (k : ℕ) (hms : ms.length = k) :
    (lowsList H j a8 ms k).length = k + 1 := by
  simp [lowsList, trk, hms]

theorem upsList_length (H : Hdr) (j b8 : ℤ) (ms : List ℤ) (k : ℕ) (hms : ms.length = k) :
    (upsList H j b8 ms k).length = k + 1 := by
  simp [upsList, trk, hms]

/-! ## evaluation of the tracked rows -/

theorem eval_lowT (H : Hdr) (hsc : H.sc = 9) (hunit : H.unit = false) (hnv : H.nv = 2 * (H.n - 1))
    (i : ℕ) (hi2 : 2 ≤ i) (hin : i ≤ H.n) (j m : ℤ) (x : ℕ → ℝ) :
    evalRow H.nv (lowT H j m i) x = (9 * (m : ℝ) + 1) * x (i - 2) + (-9 * (j : ℝ)) * x (H.n + i - 3) := by
  unfold lowT
  rw [hunit]
  simp only [Bool.false_eq_true, if_false, List.singleton_append]
  rw [ev_ent2 H.nv (rhoI i) (yvI H.n i) (by unfold rhoI; omega) (by unfold yvI; omega)
    (by unfold rhoI; omega) (by unfold yvI; omega)]
  have e1 : rhoI i - 1 = i - 2 := by unfold rhoI; omega
  have e2 : yvI H.n i - 1 = H.n + i - 3 := by unfold yvI; omega
  rw [e1, e2, hsc]
  push_cast
  ring

theorem eval_upT (H : Hdr) (hsc : H.sc = 9) (hunit : H.unit = false) (hnv : H.nv = 2 * (H.n - 1))
    (i : ℕ) (hi2 : 2 ≤ i) (hin : i ≤ H.n) (j m : ℤ) (x : ℕ → ℝ) :
    evalRow H.nv (upT H j m i) x = (9 * (m : ℝ) + 8) * x (i - 2) + (-9 * (j : ℝ)) * x (H.n + i - 3) := by
  unfold upT
  rw [hunit]
  simp only [Bool.false_eq_true, if_false, List.singleton_append]
  rw [ev_ent2 H.nv (rhoI i) (yvI H.n i) (by unfold rhoI; omega) (by unfold yvI; omega)
    (by unfold rhoI; omega) (by unfold yvI; omega)]
  have e1 : rhoI i - 1 = i - 2 := by unfold rhoI; omega
  have e2 : yvI H.n i - 1 = H.n + i - 3 := by unfold yvI; omega
  rw [e1, e2, hsc]
  push_cast
  ring

/-! ## the jump: `bid > 0` (Lemma M) -/

theorem gsOf_length (H : Hdr) (k : ℕ) : (gsOf H k).length = H.n - 1 - k := by simp [gsOf]

theorem gsOf_mem (H : Hdr) (k g : ℕ) : g ∈ gsOf H k ↔ ∃ q, q < H.n - 1 - k ∧ q + (k + 2) = g := by
  unfold gsOf
  simp only [List.mem_map, List.mem_range]

theorem dsOf_eq (H : Hdr) (bid k : ℕ) :
    dsOf H bid k = (List.range (H.n - 1 - k)).map fun q => ((dig bid q : ℕ) : ℤ) := by
  unfold dsOf
  rw [gsOf_length]

theorem zip_gs_ds (H : Hdr) (bid k : ℕ) :
    (gsOf H k).zip (dsOf H bid k) =
      (List.range (H.n - 1 - k)).map fun q => (q + (k + 2), ((dig bid q : ℕ) : ℤ)) := by
  rw [dsOf_eq]
  unfold gsOf
  exact zip_map_same (fun q => q + (k + 2)) (fun q => ((dig bid q : ℕ) : ℤ)) _

theorem jfBid_eval (H : Hdr) (hnv : H.nv = 2 * (H.n - 1)) (bid k : ℕ) (x : ℕ → ℝ) :
    evalRow H.nv (jfBidRow H bid k) x =
      ∑ q ∈ Finset.range (H.n - 1 - k), 2 * ((dig bid q : ℕ) : ℝ) * x (q + (k + 2) - 2) := by
  have hbd : ∀ p ∈ ((gsOf H k).zip (dsOf H bid k)).map (fun p : ℕ × ℤ => (rhoI p.1, 2 * p.2)), p.1 ≤ H.nv := by
    intro p hp
    rw [zip_gs_ds, List.map_map] at hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    have := List.mem_range.1 hq
    show rhoI (q + (k + 2)) ≤ H.nv
    unfold rhoI
    omega
  unfold jfBidRow
  rw [evalRow_ent H.nv _ x hbd, zip_gs_ds, List.map_map, List.map_map, sum_range_map]
  apply Finset.sum_congr rfl
  intro q hq
  simp only [Function.comp]
  rw [if_neg (by unfold rhoI; omega)]
  have e : rhoI (q + (k + 2)) - 1 = q + (k + 2) - 2 := by unfold rhoI; omega
  rw [e]
  push_cast
  ring

theorem jumpBid (H : Hdr) (hsc : H.sc = 9) (hnv : H.nv = 2 * (H.n - 1)) (hn2 : 2 ≤ H.n) (bid k : ℕ)
    (hb : 0 < bid) (hdig : ∀ q, q < H.n - 1 - k → dig bid q ≠ 0) (hkn : k + 1 ≤ H.n)
    (x : ℕ → ℝ) (hx : DomW H x) (j : ℝ)
    (hval : ∀ r ∈ valBid H bid k, 0 ≤ evalRow H.nv r x) :
    0 ≤ evalRow H.nv (jfBidRow H bid k) x / 9 ∧
    ∀ c d : ℝ, c ≤ d → evalRow H.nv (jfBidRow H bid k) x / 9 ≤ d - c →
      ∃ t ∈ Icc c d, ∀ q : Fin (H.n - 1 - k),
        1 / 9 ≤ nd (t / x (q.1 + (k + 2) - 2) + phiW H x j (q.1 + (k + 2))) := by
  have hρ : ∀ q : Fin (H.n - 1 - k), 0 < x (q.1 + (k + 2) - 2) := fun q =>
    hx.2.1 (q.1 + (k + 2)) (by omega) (by have := q.2; omega)
  have hEv := jfBid_eval H hnv bid k x
  have hSfin : evalRow H.nv (jfBidRow H bid k) x / 9 =
      ∑ q : Fin (H.n - 1 - k), ((dig bid q.1 : ℕ) : ℝ) * (2 * (1 / 9) * x (q.1 + (k + 2) - 2)) := by
    rw [hEv, Finset.sum_range, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro q _
    ring
  have hJ0 : 0 ≤ evalRow H.nv (jfBidRow H bid k) x / 9 := by
    rw [hSfin]
    apply Finset.sum_nonneg
    intro q _
    exact mul_nonneg (Nat.cast_nonneg _) (by have := hρ q; positivity)
  refine ⟨hJ0, ?_⟩
  have key := jump_M (ιG := Fin (H.n - 1 - k)) (δ := 1 / 9) (by norm_num)
    (fun q => x (q.1 + (k + 2) - 2)) (fun q => phiW H x j (q.1 + (k + 2))) (fun q => dig bid q.1) hρ
    (fun q => Nat.one_le_iff_ne_zero.2 (hdig q.1 q.2))
    (by
      intro q
      have hmem : (mk H.nv fun t => (if t = rhoI (q.1 + (k + 2)) then (((dig bid q.1 : ℕ) : ℤ)) * H.sc else 0)
          - cf (jfBidRow H bid k) t) ∈ valBid H bid k := by
        unfold valBid
        rw [zip_gs_ds]
        exact List.mem_map.2 ⟨(q.1 + (k + 2), ((dig bid q.1 : ℕ) : ℤ)),
          List.mem_map.2 ⟨q.1, List.mem_range.2 q.2, rfl⟩, rfl⟩
      have h0 := hval _ hmem
      rw [eval_mk, lin_sub, lin_single' H.nv (rhoI (q.1 + (k + 2))) _ (by unfold rhoI; have := q.2; omega) x,
        if_neg (by unfold rhoI; omega)] at h0
      have e : rhoI (q.1 + (k + 2)) - 1 = q.1 + (k + 2) - 2 := by unfold rhoI; omega
      rw [e, hsc] at h0
      have h1 : lin H.nv (cf (jfBidRow H bid k)) x = evalRow H.nv (jfBidRow H bid k) x := rfl
      rw [h1] at h0
      push_cast at h0
      show (∑ g' : Fin (H.n - 1 - k), ((dig bid g'.1 : ℕ) : ℝ) * (2 * (1 / 9) * x (g'.1 + (k + 2) - 2))) ≤
        ((dig bid q.1 : ℕ) : ℝ) * x (q.1 + (k + 2) - 2)
      rw [← hSfin]
      linarith)
  intro c d hcd hl
  rw [hSfin] at hl
  exact key c d hcd hl

/-! ## the jump: `bid = 0` (nested cascade) -/

theorem eval_cascStep_l (nv : ℕ) (l e : Row) (x : ℕ → ℝ) :
    evalRow nv (mk nv fun t => 2 * cf l t + 2 * cf e t) x = 2 * evalRow nv l x + 2 * evalRow nv e x := by
  rw [eval_mk, lin2]
  unfold evalRow
  push_cast
  ring

theorem eval_cascStep_v (nv : ℕ) (sc : ℤ) (l e : Row) (x : ℕ → ℝ) :
    evalRow nv (mk nv fun t => - cf l t + (sc - 2) * cf e t) x = - evalRow nv l x + ((sc : ℝ) - 2) * evalRow nv e x := by
  have h : (fun t => - cf l t + (sc - 2) * cf e t) = fun t => (-1 : ℤ) * cf l t + (sc - 2) * cf e t := by
    funext t; ring
  rw [h, eval_mk, lin2]
  unfold evalRow
  push_cast
  ring

theorem casc_fold (H : Hdr) (hsc : H.sc = 9) (hnv : H.nv = 2 * (H.n - 1)) (x : ℕ → ℝ) (hbox : ∀ v, 0 ≤ x v)
    (j : ℝ) :
    ∀ gs : List ℕ, (∀ g ∈ gs, 2 ≤ g ∧ g ≤ H.n) →
      evalRow H.nv (gs.foldr (cascStep H.nv H.sc) (ent H.nv [], [], true)).1 x
          = 9 * casc (1 / 9) (gs.map fun g => (x (g - 2), phiW H x j g)) ∧
      (gs.foldr (cascStep H.nv H.sc) (ent H.nv [], [], true)).2.2 = gs.isEmpty ∧
      ((∀ r ∈ (gs.foldr (cascStep H.nv H.sc) (ent H.nv [], [], true)).2.1, 0 ≤ evalRow H.nv r x) →
        cascValid (1 / 9) (gs.map fun g => (x (g - 2), phiW H x j g))) := by
  intro gs
  induction gs with
  | nil =>
    intro _
    refine ⟨?_, rfl, fun _ => trivial⟩
    simp [ev_nil, casc]
  | cons g gs ih =>
    intro hg
    obtain ⟨hg2, hgn⟩ := hg g List.mem_cons_self
    obtain ⟨ihA, ihB, ihC⟩ := ih (fun g' hg' => hg g' (List.mem_cons_of_mem _ hg'))
    have hev : evalRow H.nv (ent H.nv [(rhoI g, 1)]) x = x (g - 2) := by
      rw [ev_ent1 H.nv (rhoI g) (by unfold rhoI; omega) (by unfold rhoI; omega)]
      have e : rhoI g - 1 = g - 2 := by unfold rhoI; omega
      rw [e]; simp
    have hcons : (g :: gs).foldr (cascStep H.nv H.sc) (ent H.nv [], [], true) =
        cascStep H.nv H.sc g (gs.foldr (cascStep H.nv H.sc) (ent H.nv [], [], true)) := rfl
    rw [hcons]
    refine ⟨?_, ?_, ?_⟩
    · show evalRow H.nv (mk H.nv fun t => 2 * cf (gs.foldr (cascStep H.nv H.sc) (ent H.nv [], [], true)).1 t
          + 2 * cf (ent H.nv [(rhoI g, 1)]) t) x = _
      rw [eval_cascStep_l, ihA, hev]
      simp only [List.map_cons, casc]
      ring
    · rfl
    · intro hrows
      generalize hst : gs.foldr (cascStep H.nv H.sc) (ent H.nv [], [], true) = st at ihA ihB ihC hrows
      simp only [List.map_cons, cascValid]
      cases gs with
      | nil =>
        have hB : st.2.2 = true := ihB
        refine ⟨?_, trivial⟩
        simp only [List.map_nil, casc]
        have := hbox (g - 2)
        linarith
      | cons g2 gs2 =>
        have hB : st.2.2 = false := ihB
        have hrows' : ∀ r ∈ st.2.1, 0 ≤ evalRow H.nv r x := by
          intro r hr
          apply hrows
          unfold cascStep
          simp [hB, hr]
        have hrow : 0 ≤ evalRow H.nv (mk H.nv fun t => - cf st.1 t + (H.sc - 2) * cf (ent H.nv [(rhoI g, 1)]) t) x := by
          apply hrows
          unfold cascStep
          simp [hB]
        rw [eval_cascStep_v, ihA, hev, hsc] at hrow
        refine ⟨?_, ihC hrows'⟩
        push_cast at hrow
        linarith

theorem jumpCasc (H : Hdr) (hsc : H.sc = 9) (hnv : H.nv = 2 * (H.n - 1)) (hn2 : 2 ≤ H.n) (k : ℕ)
    (hkn : k + 1 ≤ H.n) (x : ℕ → ℝ) (hx : DomW H x) (j : ℝ)
    (hval : ∀ r ∈ (cascSt H k).2.1, 0 ≤ evalRow H.nv r x) :
    0 ≤ evalRow H.nv (cascSt H k).1 x / 9 ∧
    ∀ c d : ℝ, c ≤ d → evalRow H.nv (cascSt H k).1 x / 9 ≤ d - c →
      ∃ t ∈ Icc c d, ∀ q : Fin (H.n - 1 - k),
        1 / 9 ≤ nd (t / x (q.1 + (k + 2) - 2) + phiW H x j (q.1 + (k + 2))) := by
  have hgs : ∀ g ∈ gsOf H k, 2 ≤ g ∧ g ≤ H.n := by
    intro g hg
    obtain ⟨q, hq, rfl⟩ := (gsOf_mem H k g).1 hg
    omega
  obtain ⟨hA, -, hC⟩ := casc_fold H hsc hnv x (fun v => (hx.1 v).1) j (gsOf H k) hgs
  have hρ : ∀ r ∈ (gsOf H k).map (fun g => (x (g - 2), phiW H x j g)), 0 < r.1 := by
    intro r hr
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hr
    exact hx.2.1 g (hgs g hg).1 (hgs g hg).2
  have hJ : evalRow H.nv (cascSt H k).1 x / 9 = casc (1 / 9) ((gsOf H k).map fun g => (x (g - 2), phiW H x j g)) := by
    unfold cascSt
    rw [hA]
    ring
  refine ⟨?_, ?_⟩
  · rw [hJ]
    exact casc_nonneg (by norm_num) _ hρ
  · intro c d hcd hl
    rw [hJ] at hl
    obtain ⟨t, ht, hall⟩ := jump_cascade (δ := 1 / 9) (by norm_num) _ hρ (hC hval) c d hcd hl
    refine ⟨t, ht, fun q => ?_⟩
    have hmem : (x (q.1 + (k + 2) - 2), phiW H x j (q.1 + (k + 2))) ∈
        (gsOf H k).map (fun g => (x (g - 2), phiW H x j g)) :=
      List.mem_map.2 ⟨q.1 + (k + 2), (gsOf_mem H k _).2 ⟨q.1, q.2, rfl⟩, rfl⟩
    exact hall _ hmem

/-- both jump forms in the shape `lemma_P` wants -/
theorem jump_of_jfval (H : Hdr) (hsc : H.sc = 9) (hnv : H.nv = 2 * (H.n - 1)) (hn2 : 2 ≤ H.n) (bid k : ℕ)
    (hg : k0okB H bid k = true) (x : ℕ → ℝ) (hx : DomW H x) (j : ℝ)
    (hval : ∀ r ∈ (jfvalOf H bid k).2, 0 ≤ evalRow H.nv r x) :
    0 ≤ evalRow H.nv (jfvalOf H bid k).1 x / 9 ∧
    ∀ c d : ℝ, c ≤ d → evalRow H.nv (jfvalOf H bid k).1 x / 9 ≤ d - c →
      ∃ t ∈ Icc c d, ∀ q : Fin (H.n - 1 - k),
        1 / 9 ≤ nd (t / x (q.1 + (k + 2) - 2) + phiW H x j (q.1 + (k + 2))) := by
  have hkn : k + 1 ≤ H.n := by
    unfold k0okB at hg
    simp only [Bool.and_eq_true, Nat.ble_eq] at hg
    exact hg.1
  by_cases hb : 0 < bid
  · have hdig : ∀ q, q < H.n - 1 - k → dig bid q ≠ 0 := by
      intro q hq
      unfold k0okB at hg
      simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq] at hg
      rcases hg.2 with h0 | hall
      · omega
      · have h1 : (!Nat.beq (bid / 4 ^ q % 4) 0) = true := List.all_eq_true.1 hall q (List.mem_range.2 hq)
        intro hq0
        have h2 : bid / 4 ^ q % 4 = 0 := hq0
        rw [h2] at h1
        exact absurd h1 (by decide)
    unfold jfvalOf at hval ⊢
    rw [if_pos hb] at hval ⊢
    exact jumpBid H hsc hnv hn2 bid k hb hdig hkn x hx j hval
  · unfold jfvalOf at hval ⊢
    rw [if_neg hb] at hval ⊢
    exact jumpCasc H hsc hnv hn2 k hkn x hx j hval

/-! ## kind 0 -/

theorem eval_jz (H : Hdr) (bid k : ℕ) (x : ℕ → ℝ) (h : (jfvalOf H bid k).1.all (· == 0) = true) :
    evalRow H.nv (jfvalOf H bid k).1 x = 0 :=
  evalRow_allzero H.nv _ h x

/-- **Kind 0**: a guarded kind-0 witness all of whose facets hold at a domain point gives `GoodW`. -/
theorem k0_goal (H : Hdr) (hH : HdrOK H) (bid k w : ℕ) (ms : List ℤ) (wt : Wit)
    (hg : k0okB H bid k = true) (hms : ms.length = k) (hk : k0 H bid k w ms = some wt)
    (x : ℕ → ℝ) (hx : DomW H x) (hf : ∀ f ∈ wt.fs H.nv, 0 ≤ evalRow H.nv f x) : GoodW H x := by
  obtain ⟨hn2, hnv, hsc, hunit, hwin, hlist⟩ := id hH
  obtain ⟨j, a8, b8, hw, rfl⟩ := k0_spec H bid k w ms wt hk
  have hkn : k + 1 ≤ H.n := by
    unfold k0okB at hg
    simp only [Bool.and_eq_true, Nat.ble_eq] at hg
    exact hg.1
  have hρ := hx.2.1
  have hwmem : (j, a8, b8) ∈ H.wins := List.mem_of_getElem? hw
  have hab : a8 < b8 := hwin _ hwmem
  have hLlen := lowsList_length H j a8 ms k hms
  have hUlen := upsList_length H j b8 ms k hms
  -- pair facets, by indices
  have hpair : ∀ ia ib, ia < k + 1 → ib < k + 1 →
      ¬ (ia = ib ∧ (jfvalOf H bid k).1.all (· == 0) = true) →
      0 ≤ evalRow H.nv (pr H.nv ((lowsList H j a8 ms k).getD ia []) ((upsList H j b8 ms k).getD ib [])
        (jfvalOf H bid k).1) x := by
    intro ia ib hia hib hn
    apply hf
    unfold Wit.fs
    apply List.mem_append_right
    unfold pairsOf
    simp only [List.mem_flatMap, List.mem_filterMap, List.mem_range]
    refine ⟨ia, ?_, ib, ?_, ?_⟩
    · show ia < (lowsList H j a8 ms k).length
      rw [hLlen]; exact hia
    · show ib < (upsList H j b8 ms k).length
      rw [hUlen]; exact hib
    · exact if_neg hn
  have hvalrows : ∀ r ∈ (jfvalOf H bid k).2, 0 ≤ evalRow H.nv r x := by
    intro r hr
    apply hf
    unfold Wit.fs
    exact List.mem_append_left _ hr
  obtain ⟨hJ0, hjmp⟩ := jump_of_jfval H hsc hnv hn2 bid k hg x hx (j : ℝ) hvalrows
  have hρT : ∀ t : Fin k, 0 < x (t.1 + 2 - 2) := fun t => hρ (t.1 + 2) (by omega) (by have := t.2; omega)
  -- lower / upper ends as reals
  have valL : ∀ o : Option (Fin k), evalRow H.nv (lowRowO H j a8 ms o) x / 9 =
      lowP (1 / 9) ((a8 : ℝ) / 9) (fun t : Fin k => x (t.1 + 2 - 2)) (fun t : Fin k => phiW H x (j : ℝ) (t.1 + 2))
        (fun t : Fin k => ms.getD t.1 0) o := by
    intro o
    cases o with
    | none =>
      simp only [lowRowO, lowP]
      rw [ev_const]
    | some t =>
      have h2 : 2 ≤ t.1 + 2 := by omega
      have h3 : t.1 + 2 ≤ H.n := by have := t.2; omega
      simp only [lowRowO, lowP]
      rw [eval_lowT H hsc hunit hnv _ h2 h3]
      have hr := hρT t
      simp only [phiW]
      field_simp
      ring
  have valU : ∀ o : Option (Fin k), evalRow H.nv (upRowO H j b8 ms o) x / 9 =
      upP (1 / 9) ((b8 : ℝ) / 9) (fun t : Fin k => x (t.1 + 2 - 2)) (fun t : Fin k => phiW H x (j : ℝ) (t.1 + 2))
        (fun t : Fin k => ms.getD t.1 0) o := by
    intro o
    cases o with
    | none =>
      simp only [upRowO, upP]
      rw [ev_const]
    | some t =>
      have h2 : 2 ≤ t.1 + 2 := by omega
      have h3 : t.1 + 2 ≤ H.n := by have := t.2; omega
      simp only [upRowO, upP]
      rw [eval_upT H hsc hunit hnv _ h2 h3]
      have hr := hρT t
      simp only [phiW]
      field_simp
      ring
  have hfac : ∀ o1 o2 : Option (Fin k),
      evalRow H.nv (jfvalOf H bid k).1 x / 9 ≤
        upP (1 / 9) ((b8 : ℝ) / 9) (fun t : Fin k => x (t.1 + 2 - 2)) (fun t : Fin k => phiW H x (j : ℝ) (t.1 + 2))
          (fun t : Fin k => ms.getD t.1 0) o2 -
        lowP (1 / 9) ((a8 : ℝ) / 9) (fun t : Fin k => x (t.1 + 2 - 2)) (fun t : Fin k => phiW H x (j : ℝ) (t.1 + 2))
          (fun t : Fin k => ms.getD t.1 0) o1 := by
    intro o1 o2
    by_cases hd : o1 = o2 ∧ (jfvalOf H bid k).1.all (· == 0) = true
    · -- diagonal pair skipped: J = 0 and the diagonal holds by itself
      obtain ⟨h12, hz⟩ := hd
      subst h12
      rw [eval_jz H bid k x hz]
      cases o1 with
      | none =>
        simp only [lowP, upP]
        have : (a8 : ℝ) < b8 := by exact_mod_cast hab
        linarith
      | some t =>
        have := diag_P (δ := 1 / 9) (a := (a8 : ℝ) / 9) (b := (b8 : ℝ) / 9) (by norm_num)
          (ρ := fun t : Fin k => x (t.1 + 2 - 2)) (φ := fun t : Fin k => phiW H x (j : ℝ) (t.1 + 2))
          (m := fun t : Fin k => ms.getD t.1 0) hρT t
        simpa using this
    · have hne : ¬ (optIdx o1 = optIdx o2 ∧ (jfvalOf H bid k).1.all (· == 0) = true) := by
        intro h
        exact hd ⟨optIdx_inj _ _ h.1, h.2⟩
      have hi1 : optIdx o1 < k + 1 := by
        cases o1 with
        | none => simp [optIdx]
        | some t => simp only [optIdx]; have := t.2; omega
      have hi2 : optIdx o2 < k + 1 := by
        cases o2 with
        | none => simp [optIdx]
        | some t => simp only [optIdx]; have := t.2; omega
      have h0 := hpair _ _ hi1 hi2 hne
      rw [lowsList_getD H j a8 ms k hms, upsList_getD H j b8 ms k hms, evalRow_pr] at h0
      rw [← valL o1, ← valU o2]
      linarith
  obtain ⟨t, ht, htr, hsk⟩ := lemma_P (ιT := Fin k) (ιG := Fin (H.n - 1 - k)) (δ := 1 / 9) (by norm_num)
    ((a8 : ℝ) / 9) ((b8 : ℝ) / 9) (fun t : Fin k => x (t.1 + 2 - 2))
    (fun t : Fin k => phiW H x (j : ℝ) (t.1 + 2)) (fun t : Fin k => ms.getD t.1 0) hρT
    (fun q : Fin (H.n - 1 - k) => x (q.1 + (k + 2) - 2)) (fun q => phiW H x (j : ℝ) (q.1 + (k + 2)))
    (evalRow H.nv (jfvalOf H bid k).1 x / 9) hJ0
    (fun c d hcd hl => hjmp c d hcd hl) hfac
  refine ⟨(j, a8, b8), hwmem, t, ht.1, ht.2, ?_⟩
  intro i hi hi'
  show 1 / 9 ≤ nd ((t + (j : ℝ) * x (H.n + i - 3)) / x (i - 2))
  rw [add_div]
  by_cases hik : i ≤ k + 1
  · have h1 := htr ⟨i - 2, by omega⟩
    simp only [show i - 2 + 2 = i by omega] at h1
    exact h1
  · have h1 := hsk ⟨i - k - 2, by omega⟩
    simp only [show i - k - 2 + (k + 2) = i by omega] at h1
    exact h1

end Delta5.N7acc.M1
