import Mathlib
import LRSpectrumFull.Delta5.N7.M1.M1B

/-!
# N7.M1.M1C: kind 2 (Lemma ICW) and the leaf link (LEAN_M1, 2026-12-27, Sonnet 5.5)

NOT COMPILED.  Port of `leaf2_sound` (K5/St9/SoundD9) to the WLeaf rows (`k2`, `k2Aux`, `k2Ent`, `evalRow`).
Main results: `k2_goal`, `readWitV_spec`, `leaf_link`.
-/

open CoveringAtInfinity Set

namespace Delta5.N7acc.M1
open Delta5.N7acc
open RiffordN6D9 (icwLo icwUp gapLo gapHi lemma_ICW)

/-! ## list lemmas -/

theorem zip_mem_idx {α β : Type _} : ∀ (l : List α) (m : List β) (t : ℕ) (a : α) (b : β),
    l[t]? = some a → m[t]? = some b → (a, b) ∈ l.zip m := by
  intro l
  induction l with
  | nil => intro m t a b h; simp at h
  | cons a0 l ih =>
    intro m t a b ha hb
    cases m with
    | nil => simp at hb
    | cons b0 m =>
      cases t with
      | zero =>
        simp at ha hb
        subst ha; subst hb
        simp
      | succ s =>
        simp only [List.getElem?_cons_succ] at ha hb
        exact List.mem_cons_of_mem _ (ih m s a b ha hb)

theorem drop_drop' {α : Type _} (l : List α) (a b : ℕ) : (l.drop a).drop b = l.drop (a + b) := by
  rw [List.drop_drop]

theorem qOf_spec {α : Type _} (l : List α) (e : α) [Decidable (e ∈ l)] (h : e ∈ l) :
    ∃ hq : (if h : e ∈ l then (List.mem_iff_getElem.1 h).choose else 0) < l.length,
      l[(if h : e ∈ l then (List.mem_iff_getElem.1 h).choose else 0)] = e := by
  rw [dif_pos h]
  obtain ⟨hq, he⟩ := (List.mem_iff_getElem.1 h).choose_spec
  exact ⟨hq, he⟩

theorem cast_toNat (je : ℤ) (h : 1 ≤ je) : ((je.toNat : ℕ) : ℝ) = (je : ℝ) := by
  have h2 := Int.toNat_of_nonneg (show 0 ≤ je by omega)
  exact_mod_cast h2

/-! ## rows of one cluster entry -/

def loRowK (H : Hdr) (c : ℕ) (je kap a8 : ℤ) (msq : List ℤ) {k : ℕ} : Option (Fin k) → Row
  | none => ent H.nv [(0, a8), (rhoI c, -(H.sc * kap + 1))]
  | some t => ent H.nv ([(rhoI (t.1 + 2), H.sc * msq.getD t.1 0 + 1)] ++
      (if H.unit then [] else [(yvI H.n (t.1 + 2), -H.sc * je)]) ++ [(rhoI c, -(H.sc * kap + 1))])

def upRowK (H : Hdr) (c : ℕ) (je kap b8 : ℤ) (msq : List ℤ) {k : ℕ} : Option (Fin k) → Row
  | none => ent H.nv [(0, b8), (rhoI c, -(H.sc * kap + H.sc - 1))]
  | some t => ent H.nv ([(rhoI (t.1 + 2), H.sc * msq.getD t.1 0 + H.sc - 1)] ++
      (if H.unit then [] else [(yvI H.n (t.1 + 2), -H.sc * je)]) ++ [(rhoI c, -(H.sc * kap + H.sc - 1))])

theorem k2Ent_mem (H : Hdr) (k c : ℕ) (je kap a8 b8 : ℤ) (msq : List ℤ) (hm : msq.length = k) :
    (∀ o : Option (Fin k), (je, loRowK H c je kap a8 msq o) ∈ (k2Ent H k c je kap a8 b8 msq).1) ∧
    (∀ o : Option (Fin k), (je, upRowK H c je kap b8 msq o) ∈ (k2Ent H k c je kap a8 b8 msq).2) := by
  have hz : ∀ t : Fin k, (t.1 + 2, msq.getD t.1 0) ∈ (((List.range k).map (· + 2)).zip msq) := by
    intro t
    apply zip_mem_idx _ _ t.1
    · simp [t.2]
    · rw [List.getD_eq_getElem _ _ (by omega)]
      exact List.getElem?_eq_getElem (by omega)
  constructor
  · intro o
    cases o with
    | none => exact List.mem_cons_self
    | some t =>
      exact List.mem_cons_of_mem _ (List.mem_map.2 ⟨(t.1 + 2, msq.getD t.1 0), hz t, rfl⟩)
  · intro o
    cases o with
    | none => exact List.mem_cons_self
    | some t =>
      exact List.mem_cons_of_mem _ (List.mem_map.2 ⟨(t.1 + 2, msq.getD t.1 0), hz t, rfl⟩)

theorem k2Aux_cons (H : Hdr) (hu : H.unit = false) (k c : ℕ) (je kap : ℤ) (es : List (ℤ × ℤ)) (w : ℕ)
    (ws : List ℕ) (ms : List ℤ) (los ups : List (ℤ × Row))
    (h : k2Aux H k c ((je, kap) :: es) (w :: ws) ms = some (los, ups)) :
    ∃ a8 b8 l2 u2, H.wins[w]? = some (je, a8, b8) ∧ k2Aux H k c es ws (ms.drop k) = some (l2, u2) ∧
      los = (k2Ent H k c je kap a8 b8 (ms.take k)).1 ++ l2 ∧
      ups = (k2Ent H k c je kap a8 b8 (ms.take k)).2 ++ u2 := by
  unfold k2Aux at h
  cases hw : H.wins[w]? with
  | none => rw [hw] at h; simp at h
  | some v =>
    obtain ⟨jw, a8, b8⟩ := v
    rw [hw] at h
    by_cases hj : jw = je
    · subst hj
      have e : (!H.unit && jw != jw) = false := by simp
      simp only [e, Bool.false_eq_true, ↓reduceIte] at h
      cases hr : k2Aux H k c es ws (ms.drop k) with
      | none => rw [hr] at h; simp at h
      | some r =>
        obtain ⟨l2, u2⟩ := r
        rw [hr] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        exact ⟨a8, b8, l2, u2, rfl, rfl, h.1.symm, h.2.symm⟩
    · have e : (!H.unit && jw != je) = true := by simp [hu, hj]
      simp only [e, ↓reduceIte] at h
      simp at h

/-- forward spec of `k2Aux`: every entry has its window and all its end rows present -/
theorem k2Aux_spec (H : Hdr) (hu : H.unit = false) (k c : ℕ) :
    ∀ (es : List (ℤ × ℤ)) (ws : List ℕ) (ms : List ℤ) (los ups : List (ℤ × Row)),
      ms.length = es.length * k →
      k2Aux H k c es ws ms = some (los, ups) →
      ∀ q (hq : q < es.length), ∃ w a8 b8, ws[q]? = some w ∧ H.wins[w]? = some ((es[q]).1, a8, b8) ∧
        ∀ o : Option (Fin k),
          ((es[q]).1, loRowK H c (es[q]).1 (es[q]).2 a8 ((ms.drop (q * k)).take k) o) ∈ los ∧
          ((es[q]).1, upRowK H c (es[q]).1 (es[q]).2 b8 ((ms.drop (q * k)).take k) o) ∈ ups := by
  intro es
  induction es with
  | nil => intro ws ms los ups _ _ q hq; simp at hq
  | cons e0 es ih =>
    intro ws ms los ups hms h q hq
    obtain ⟨je, kap⟩ := e0
    cases ws with
    | nil => simp [k2Aux] at h
    | cons w ws =>
      obtain ⟨a8, b8, l2, u2, hw, hr, hlos, hups⟩ := k2Aux_cons H hu k c je kap es w ws ms los ups h
      have hms' : (ms.drop k).length = es.length * k := by
        rw [List.length_drop, hms]
        simp [Nat.succ_mul]
      have hmq : (ms.take k).length = k := by
        rw [List.length_take, hms]
        simp [Nat.succ_mul]
      cases q with
      | zero =>
        refine ⟨w, a8, b8, by simp, by simpa using hw, fun o => ?_⟩
        have hm := k2Ent_mem H k c je kap a8 b8 (ms.take k) hmq
        simp only [List.getElem_cons_zero, Nat.zero_mul, List.drop_zero]
        rw [hlos, hups]
        exact ⟨List.mem_append_left _ (hm.1 o), List.mem_append_left _ (hm.2 o)⟩
      | succ q =>
        have hq' : q < es.length := by simpa using hq
        obtain ⟨w', a8', b8', hw1, hw2, hrest⟩ := ih ws (ms.drop k) l2 u2 hms' hr q hq'
        refine ⟨w', a8', b8', by simpa using hw1, by simpa using hw2, fun o => ?_⟩
        have hdd : ms.drop ((q + 1) * k) = (ms.drop k).drop (q * k) := by
          rw [drop_drop', show k + q * k = (q + 1) * k by ring]
        simp only [List.getElem_cons_succ]
        rw [hdd, hlos, hups]
        exact ⟨List.mem_append_right _ (hrest o).1, List.mem_append_right _ (hrest o).2⟩

/-! ## evaluation of the rows -/

theorem eval_loRowK (H : Hdr) (hsc : H.sc = 9) (hunit : H.unit = false) (hnv : H.nv = 2 * (H.n - 1))
    (k c : ℕ) (hc : c = k + 2) (hcn : c ≤ H.n) (hk : k + 2 ≤ H.n) (je kap a8 : ℤ) (msq : List ℤ)
    (x : ℕ → ℝ) (o : Option (Fin k)) :
    evalRow H.nv (loRowK H c je kap a8 msq o) x =
      match o with
      | none => (a8 : ℝ) - (9 * (kap : ℝ) + 1) * x k
      | some t => (9 * (msq.getD t.1 0 : ℝ) + 1) * x t.1 + (-9 * (je : ℝ)) * x (H.n + t.1 + 2 - 3)
          - (9 * (kap : ℝ) + 1) * x k := by
  cases o with
  | none =>
    show evalRow H.nv (loRowK H c je kap a8 msq (none : Option (Fin k))) x = (a8 : ℝ) - (9 * (kap : ℝ) + 1) * x k
    simp only [loRowK]
    rw [ev_const1 H.nv (rhoI c) (by unfold rhoI; omega) (by unfold rhoI; omega)]
    have e : rhoI c - 1 = k := by unfold rhoI; omega
    rw [e, hsc]
    push_cast
    ring
  | some t =>
    have ht := t.2
    show evalRow H.nv (loRowK H c je kap a8 msq (some t)) x = (9 * (msq.getD t.1 0 : ℝ) + 1) * x t.1
      + (-9 * (je : ℝ)) * x (H.n + t.1 + 2 - 3) - (9 * (kap : ℝ) + 1) * x k
    simp only [loRowK, hunit, Bool.false_eq_true, if_false, List.singleton_append, List.cons_append,
      List.nil_append]
    rw [ev_ent3 H.nv (rhoI (t.1 + 2)) (yvI H.n (t.1 + 2)) (rhoI c) (by unfold rhoI; omega)
      (by unfold yvI; omega) (by unfold rhoI; omega) (by unfold rhoI; omega) (by unfold yvI; omega)
      (by unfold rhoI; omega)]
    have e1 : rhoI (t.1 + 2) - 1 = t.1 := by unfold rhoI; omega
    have e2 : yvI H.n (t.1 + 2) - 1 = H.n + t.1 + 2 - 3 := by unfold yvI; omega
    have e3 : rhoI c - 1 = k := by unfold rhoI; omega
    rw [e1, e2, e3, hsc]
    push_cast
    ring

theorem eval_upRowK (H : Hdr) (hsc : H.sc = 9) (hunit : H.unit = false) (hnv : H.nv = 2 * (H.n - 1))
    (k c : ℕ) (hc : c = k + 2) (hcn : c ≤ H.n) (hk : k + 2 ≤ H.n) (je kap b8 : ℤ) (msq : List ℤ)
    (x : ℕ → ℝ) (o : Option (Fin k)) :
    evalRow H.nv (upRowK H c je kap b8 msq o) x =
      match o with
      | none => (b8 : ℝ) - (9 * (kap : ℝ) + 8) * x k
      | some t => (9 * (msq.getD t.1 0 : ℝ) + 8) * x t.1 + (-9 * (je : ℝ)) * x (H.n + t.1 + 2 - 3)
          - (9 * (kap : ℝ) + 8) * x k := by
  cases o with
  | none =>
    show evalRow H.nv (upRowK H c je kap b8 msq (none : Option (Fin k))) x = (b8 : ℝ) - (9 * (kap : ℝ) + 8) * x k
    simp only [upRowK]
    rw [ev_const1 H.nv (rhoI c) (by unfold rhoI; omega) (by unfold rhoI; omega)]
    have e : rhoI c - 1 = k := by unfold rhoI; omega
    rw [e, hsc]
    push_cast
    ring
  | some t =>
    have ht := t.2
    show evalRow H.nv (upRowK H c je kap b8 msq (some t)) x = (9 * (msq.getD t.1 0 : ℝ) + 8) * x t.1
      + (-9 * (je : ℝ)) * x (H.n + t.1 + 2 - 3) - (9 * (kap : ℝ) + 8) * x k
    simp only [upRowK, hunit, Bool.false_eq_true, if_false, List.singleton_append, List.cons_append,
      List.nil_append]
    rw [ev_ent3 H.nv (rhoI (t.1 + 2)) (yvI H.n (t.1 + 2)) (rhoI c) (by unfold rhoI; omega)
      (by unfold yvI; omega) (by unfold rhoI; omega) (by unfold rhoI; omega) (by unfold yvI; omega)
      (by unfold rhoI; omega)]
    have e1 : rhoI (t.1 + 2) - 1 = t.1 := by unfold rhoI; omega
    have e2 : yvI H.n (t.1 + 2) - 1 = H.n + t.1 + 2 - 3 := by unfold yvI; omega
    have e3 : rhoI c - 1 = k := by unfold rhoI; omega
    rw [e1, e2, e3, hsc]
    push_cast
    ring

/-! ## sortedness -/

theorem rho_anti (H : Hdr) (x : ℕ → ℝ) (hx : DomW H x) :
    ∀ a b, 2 ≤ a → a ≤ b → b ≤ H.n → x (b - 2) ≤ x (a - 2) := by
  intro a b ha hab hbn
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ b hab ih =>
    have h2 := ih (by omega)
    have e : b + 1 - 2 = b - 1 := by omega
    have e' : b + 1 - 2 = b - 2 + 1 := by omega
    have h3 := hx.2.2 b (by omega) (by omega)
    rw [show b + 1 - 2 = b - 1 by omega]
    exact le_trans h3 h2

theorem facet_eval (nv c : ℕ) (hc1 : 1 ≤ rhoI c) (hcn : rhoI c ≤ nv) (A B S : ℤ) (r1 r2 : Row) (x : ℕ → ℝ) :
    evalRow nv (mk nv fun t => A * cf r1 t - B * cf r2 t - (if t = rhoI c then S else 0)) x =
      (A : ℝ) * evalRow nv r1 x - (B : ℝ) * evalRow nv r2 x - (S : ℝ) * x (rhoI c - 1) := by
  rw [eval_mk]
  have h1 := lin_sub nv (fun t => A * cf r1 t - B * cf r2 t) (fun t => if t = rhoI c then S else 0) x
  have h2 := lin_sub nv (fun t => A * cf r1 t) (fun t => B * cf r2 t) x
  have h3 := lin_smul nv A (cf r1) x
  have h4 := lin_smul nv B (cf r2) x
  have h5 := lin_single' nv (rhoI c) S hcn x
  rw [h1, h2, h3, h4, h5, if_neg (by omega)]
  rfl

/-! ## kind 2 -/

theorem k2_goal (H : Hdr) (hH : HdrOK H) (lid : ℕ) (f : ℕ) (es : List (ℤ × ℤ)) (hl : H.lists[lid]? = some (f, es))
    (hC : RiffordN6D9.St (f - 1) (es.map entN)) (ws : List ℕ) (ms : List ℤ) (wt : Wit)
    (hws : ws.length = es.length) (hms : ms.length = es.length * (H.n - 1 - f))
    (hk : k2 H lid ws ms = some wt) (x : ℕ → ℝ) (hx : DomW H x)
    (hf : ∀ r ∈ wt.fs H.nv, 0 ≤ evalRow H.nv r x) : GoodW H x := by
  obtain ⟨hn2, hnv, hsc, hunit, hwin, hlist⟩ := hH
  have hLmem : (f, es) ∈ H.lists := List.mem_of_getElem? hl
  obtain ⟨hf2, hfn, hej⟩ := hlist _ hLmem
  simp only at hf2 hfn hej
  set k := H.n - 1 - f with hkdef
  have hck : k + 2 ≤ H.n := by omega
  -- unfold k2
  unfold k2 at hk
  rw [hl] at hk
  dsimp only at hk
  cases hz : k2Aux H k (k + 2) es ws ms with
  | none => rw [hz] at hk; simp at hk
  | some r =>
    obtain ⟨los, ups⟩ := r
    rw [hz] at hk
    dsimp only at hk
    have hwt := Option.some.inj hk
    subst hwt
    have hspec := k2Aux_spec H hunit k (k + 2) es ws ms los ups hms hz
    choose! W A8 B8 hW hwq hends using hspec
    -- entry bookkeeping
    set es' : List (ℕ × ℤ) := es.map entN with hes'
    have hlen : es'.length = es.length := by simp [hes']
    let qf : ℕ × ℤ → ℕ := fun e => if h : e ∈ es' then (List.mem_iff_getElem.1 h).choose else 0
    have hqf : ∀ e ∈ es', ∃ hq : qf e < es.length, entN (es[qf e]) = e := by
      intro e he
      obtain ⟨hq, h2⟩ := qOf_spec es' e he
      refine ⟨by rw [← hlen]; exact hq, ?_⟩
      have : es'[qf e]'hq = entN (es[qf e]'(by rw [← hlen]; exact hq)) := by
        simp [hes']
      rw [← this]; exact h2
    have hE1 : ∀ e ∈ es', ∀ hq : qf e < es.length, (es[qf e]).1.toNat = e.1 := by
      intro e he hq
      obtain ⟨hq', h2⟩ := hqf e he
      exact congrArg Prod.fst h2
    have hE2 : ∀ e ∈ es', ∀ hq : qf e < es.length, e.2 = (es[qf e]).2 := by
      intro e he hq
      obtain ⟨hq', h2⟩ := hqf e he
      exact (congrArg Prod.snd h2).symm
    have hDil : ∀ e ∈ es', ∀ hq : qf e < es.length, (e.1 : ℝ) = (((es[qf e]).1 : ℤ) : ℝ) := by
      intro e he hq
      rw [← hE1 e he hq]
      exact (cast_toNat _ (hej _ (List.getElem_mem hq)))
    have hj : ∀ e ∈ es', 1 ≤ e.1 := by
      intro e he
      obtain ⟨hq, -⟩ := hqf e he
      have h1 := hE1 e he hq
      have h2 := hej _ (List.getElem_mem hq)
      omega
    -- the ICW data
    have hρpos : ∀ i, 2 ≤ i → i ≤ H.n → 0 < x (i - 2) := fun i h1 h2 => hx.2.1 i h1 h2
    have hρc : 0 < x k := by simpa using hρpos (k + 2) (by omega) hck
    have hρT : ∀ t : Fin k, 0 < x t.1 := fun t => by
      simpa using hρpos (t.1 + 2) (by omega) (by have := t.2; omega)
    have hfacet : ∀ u ∈ ups, ∀ l ∈ los,
        0 ≤ evalRow H.nv (mk H.nv fun t => l.1 * cf u.2 t - u.1 * cf l.2 t
          - (if t = rhoI (k + 2) then H.sc * u.1 * l.1 else 0)) x := by
      intro u hu l hl
      apply hf
      unfold Wit.fs
      apply List.mem_append_left
      exact List.mem_flatMap.2 ⟨u, hu, List.mem_map.2 ⟨l, hl, rfl⟩⟩
    have hfac : ∀ e ∈ es', ∀ e' ∈ es', ∀ a b : Option (Fin k),
        0 ≤ (e'.1 : ℝ) * icwUp (1 / x k) (fun t : Fin k => 1 / x t.1)
              (fun t : Fin k => x (H.n + t.1 + 2 - 3) / x t.1)
              (fun e => ((B8 (qf e) : ℤ) : ℝ) / 9)
              (fun e t => ((ms.drop (qf e * k)).take k).getD t.1 0) e b
          - e.1 * icwLo (1 / x k) (fun t : Fin k => 1 / x t.1)
              (fun t : Fin k => x (H.n + t.1 + 2 - 3) / x t.1)
              (fun e => ((A8 (qf e) : ℤ) : ℝ) / 9)
              (fun e t => ((ms.drop (qf e * k)).take k).getD t.1 0) e' a
          - (e.1 : ℝ) * e'.1 * (1 / (1 / x k)) := by
      intro e he e' he' a b
      obtain ⟨hq, -⟩ := hqf e he
      obtain ⟨hq', -⟩ := hqf e' he'
      have hDe := hDil e he hq
      have hDe' := hDil e' he' hq'
      have hu := (hends (qf e) hq b).2
      have hlo := (hends (qf e') hq' a).1
      have hfc := hfacet _ hu _ hlo
      dsimp only at hfc
      have e3 : rhoI (k + 2) - 1 = k := by unfold rhoI; omega
      rw [facet_eval H.nv (k + 2) (by unfold rhoI; omega) (by unfold rhoI; omega), e3] at hfc
      have vU : evalRow H.nv (upRowK H (k + 2) (es[qf e]).1 (es[qf e]).2 (B8 (qf e))
          ((ms.drop (qf e * k)).take k) b) x =
          9 * icwUp (1 / x k) (fun t : Fin k => 1 / x t.1) (fun t : Fin k => x (H.n + t.1 + 2 - 3) / x t.1)
            (fun e => ((B8 (qf e) : ℤ) : ℝ) / 9) (fun e t => ((ms.drop (qf e * k)).take k).getD t.1 0) e b := by
        rw [eval_upRowK H hsc hunit hnv k (k + 2) rfl (by omega) hck _ _ _ _ x b]
        have h2 := hE2 e he hq
        cases b with
        | none =>
          simp only [icwUp, h2]
          field_simp
        | some t =>
          have hr := hρT t
          simp only [icwUp, gapHi, h2, hDe]
          field_simp
          ring
      have vL : evalRow H.nv (loRowK H (k + 2) (es[qf e']).1 (es[qf e']).2 (A8 (qf e'))
          ((ms.drop (qf e' * k)).take k) a) x =
          9 * icwLo (1 / x k) (fun t : Fin k => 1 / x t.1) (fun t : Fin k => x (H.n + t.1 + 2 - 3) / x t.1)
            (fun e => ((A8 (qf e) : ℤ) : ℝ) / 9) (fun e t => ((ms.drop (qf e * k)).take k).getD t.1 0) e' a := by
        rw [eval_loRowK H hsc hunit hnv k (k + 2) rfl (by omega) hck _ _ _ _ x a]
        have h2 := hE2 e' he' hq'
        cases a with
        | none =>
          simp only [icwLo, h2]
          field_simp
        | some t =>
          have hr := hρT t
          simp only [icwLo, gapLo, h2, hDe']
          field_simp
          ring
      simp only [show ∀ t : ℕ, H.n + t + 2 - 3 = H.n + t - 1 from fun t => by omega] at vU vL ⊢
      rw [vU, vL] at hfc
      have h1 : 1 / (1 / x k) = x k := by field_simp
      rw [h1, hDe, hDe']
      push_cast [hsc] at hfc
      nlinarith [hfc]
    have hSt : RiffordN6D9.St (f - 1) es' := hC
    have hle : ∀ i : Fin (f - 1), 1 / x k ≤ 1 / x (k + 2 + 1 + i.1 - 2) := by
      intro i
      have hi : k + 2 + 1 + i.1 ≤ H.n := by have := i.2; omega
      have hpos := hρpos (k + 2 + 1 + i.1) (by omega) hi
      have hanti := rho_anti H x hx (k + 2) (k + 2 + 1 + i.1) (by omega) (by omega) hi
      rw [show k + 2 - 2 = k by omega] at hanti
      exact one_div_le_one_div_of_le hpos hanti
    obtain ⟨e, hel, s, hA, hB, hbase, hclu, htr⟩ := lemma_ICW (m := f - 1) (ι := Fin k) es' hSt hj (1 / x k)
      (x (H.n + (k + 2) - 3) / x k)
      (fun i : Fin (f - 1) => 1 / x (k + 2 + 1 + i.1 - 2))
      (fun i : Fin (f - 1) => x (H.n + (k + 2 + 1 + i.1) - 3) / x (k + 2 + 1 + i.1 - 2))
      (by positivity) hle (fun t : Fin k => 1 / x t.1) (fun t : Fin k => x (H.n + t.1 + 2 - 3) / x t.1)
      (fun t => by have := hρT t; positivity)
      (fun e => ((A8 (qf e) : ℤ) : ℝ) / 9) (fun e => ((B8 (qf e) : ℤ) : ℝ) / 9)
      (fun e t => ((ms.drop (qf e * k)).take k).getD t.1 0) hfac
    obtain ⟨hq, -⟩ := hqf e hel
    have hDe := hDil e hel hq
    have hwmem : ((es[qf e]).1, A8 (qf e), B8 (qf e)) ∈ H.wins := List.mem_of_getElem? (hwq (qf e) hq)
    refine ⟨_, hwmem, s, hA, hB, fun i hi hi' => ?_⟩
    show 1 / 9 ≤ nd ((s + (((es[qf e]).1 : ℤ) : ℝ) * x (H.n + i - 3)) / x (i - 2))
    have hri := hρpos i hi hi'
    by_cases h1 : i ≤ k + 1
    · have := htr ⟨i - 2, by omega⟩
      have e1 : H.n + (i - 2) + 2 - 3 = H.n + i - 3 := by omega
      simp only [e1] at this
      rw [hDe] at this
      have e2 : (1 / 9 : ℝ) ≤ nd ((((es[qf e]).1 : ℤ) : ℝ) * (x (H.n + i - 3) / x (i - 2)) + s * (1 / x (i - 2))) := this
      have e3 : (((es[qf e]).1 : ℤ) : ℝ) * (x (H.n + i - 3) / x (i - 2)) + s * (1 / x (i - 2)) =
          (s + (((es[qf e]).1 : ℤ) : ℝ) * x (H.n + i - 3)) / x (i - 2) := by ring
      rwa [e3] at e2
    by_cases h2 : i = k + 2
    · subst h2
      rw [hDe] at hbase
      have e3 : (((es[qf e]).1 : ℤ) : ℝ) * (x (H.n + (k + 2) - 3) / x k) + s * (1 / x k) =
          (s + (((es[qf e]).1 : ℤ) : ℝ) * x (H.n + (k + 2) - 3)) / x k := by ring
      rw [e3] at hbase
      simpa using hbase
    · have := hclu ⟨i - (k + 3), by omega⟩
      have e1 : k + 2 + 1 + (i - (k + 3)) = i := by omega
      simp only [e1] at this
      rw [hDe] at this
      have e3 : (((es[qf e]).1 : ℤ) : ℝ) * (x (H.n + i - 3) / x (i - 2)) + s * (1 / x (i - 2)) =
          (s + (((es[qf e]).1 : ℤ) : ℝ) * x (H.n + i - 3)) / x (i - 2) := by ring
      rwa [e3] at this

/-! ## the reader specification and the leaf link -/

theorem readWitV_spec (H : Hdr) (U : List ℕ) (ts : List ℕ) (wt : Wit) (ts' : List ℕ)
    (h : readWitV H U ts = some (wt, ts')) :
    (∃ bid k w ms, k0okB H bid k = true ∧ ms.length = k ∧ k0 H bid k w ms = some wt) ∨
    (∃ lid f es ws ms, lid ∈ U ∧ H.lists[lid]? = some (f, es) ∧ ws.length = es.length ∧
      ms.length = es.length * (H.n - 1 - f) ∧ k2 H lid ws ms = some wt) := by
  unfold readWitV at h
  by_cases hg : wguard H U ts = true
  · rw [if_pos hg] at h
    rcases ts with _ | ⟨kind, ts1⟩
    · simp [readWit] at h
    · unfold readWit at h
      dsimp only at h
      by_cases h0 : kind = 0
      · subst h0
        rw [if_pos rfl] at h
        rcases ts1 with _ | ⟨bid, _ | ⟨k, _ | ⟨w, ts3⟩⟩⟩
        · simp at h
        · simp at h
        · simp at h
        · dsimp only at h
          cases hs : readSigned k ts3 with
          | none => rw [hs] at h; simp at h
          | some r =>
            obtain ⟨ms, ts''⟩ := r
            rw [hs] at h
            dsimp only at h
            cases hk : k0 H bid k w ms with
            | none => rw [hk] at h; simp at h
            | some wt' =>
              rw [hk] at h
              dsimp only at h
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, -⟩ := h
              left
              exact ⟨bid, k, w, ms, by simpa [wguard] using hg, readSigned_len k ts3 ms ts'' hs, hk⟩
      · rw [if_neg h0] at h
        by_cases h2 : kind = 2
        · subst h2
          rw [if_pos rfl] at h
          rcases ts1 with _ | ⟨lid, ts3⟩
          · simp at h
          · dsimp only at h
            cases hL : H.lists[lid]? with
            | none => rw [hL] at h; simp at h
            | some L =>
              obtain ⟨f, es⟩ := L
              rw [hL] at h
              dsimp only at h
              cases hn : readNats es.length ts3 with
              | none => rw [hn] at h; simp at h
              | some r =>
                obtain ⟨ws, ts4⟩ := r
                rw [hn] at h
                dsimp only at h
                cases hs : readSigned (es.length * (H.n - 1 - f)) ts4 with
                | none => rw [hs] at h; simp at h
                | some r2 =>
                  obtain ⟨ms, ts5⟩ := r2
                  rw [hs] at h
                  dsimp only at h
                  cases hk : k2 H lid ws ms with
                  | none => rw [hk] at h; simp at h
                  | some wt' =>
                    rw [hk] at h
                    dsimp only at h
                    simp only [Option.some.injEq, Prod.mk.injEq] at h
                    obtain ⟨rfl, -⟩ := h
                    right
                    exact ⟨lid, f, es, ws, ms, by simpa [wguard] using hg, hL,
                      readNats_len _ ts3 ws ts4 hn, readSigned_len _ ts4 ms ts5 hs, hk⟩
        · rw [if_neg h2] at h
          simp at h
  · rw [if_neg hg] at h
    simp at h

/-- **the link**: a leaf delivered by the guarded walker, all facets `>= 0` at `x`, gives `GoalW`.
`CascOKOn H U` is the only external hypothesis. -/
theorem leaf_link (H : Hdr) (hH : HdrOK H) (U : List ℕ) (hC : CascOKOn H U) (fs : List (List ℤ))
    (hl : LeafV H U fs) (x : ℕ → ℝ) (hf : ∀ r ∈ fs, 0 ≤ evalRow H.nv r x) : GoalW H x := by
  intro hx
  obtain ⟨ts, wt, ts', hrd, rfl⟩ := hl
  rcases readWitV_spec H U ts wt ts' hrd with
    ⟨bid, k, w, ms, hg, hms, hk⟩ | ⟨lid, f, es, ws, ms, hlU, hL, hws, hms, hk⟩
  · exact k0_goal H hH bid k w ms wt hg hms hk x hx hf
  · exact k2_goal H hH lid f es hL (hC lid hlU (f, es) hL) ws ms wt hws hms hk x hx hf

end Delta5.N7acc.M1
