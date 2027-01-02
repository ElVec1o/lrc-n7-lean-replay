import Mathlib
import LRSpectrumFull.Delta5.N7.KC2.Farkas

/-!
# N7.KC2.Run: STEP 4 of the plan, the machine invariant and `chunk_closedKC`, CONDITIONAL on the leaf obligation (KC2_IMPL, 2027-01-02)

Proved here (no `sorry`): `run_sound` (list induction over the tokens with the explicit stack), the lemma case (`lem_step_ok`), the cut case
(`cut_step`/`good_split`), the hole case, `tableOK` soundness and `chunk_closedKC`.
NOT proved here: `LeafSound`, the soundness of the KC2 leaf `leafBad` (it is a hypothesis of `run_sound` and `chunk_closedKC`); see
`LeafSound` and REPORT.md.
-/

namespace KC2
open Delta5.N7acc Delta5.N7acc.Q Delta5.N7acc.M1

lemma brec_true {a b : Bool} (h : Bool.rec (motive := fun _ => Bool) false a b = true) : b = true ∧ a = true := by
  cases b
  · exact absurd h Bool.false_ne_true
  · exact ⟨rfl, h⟩

/-- the leaf obligation: a leaf token whose check `leafBad` passes on the lemma stack `K` closes the cell `T` -/
def LeafSound (H : Hdr) (U : List ℕ) (kp : KC2.Par) (p : Q.Par) : Prop :=
  ∀ T K S : ℕ, ValidT p T → KOK p T K → leafBad kp K S = 0 → SemH H U p T []

/-- well-formedness of the explicit stack (pairs `T`, `K`) -/
def SOK (p : Q.Par) : List ℕ → Prop
  | [] => True
  | [_] => False
  | Tp :: Kp :: r => ValidT p Tp ∧ KOK p Tp Kp ∧ SOK p r

def SGood (p : Q.Par) (G : (ℕ → ℝ) → Prop) : List ℕ → Prop
  | Tp :: _ :: r => Good p G Tp ∧ SGood p G r
  | _ => True

lemma good_split (p : Q.Par) (hp : PF p) (G : (ℕ → ℝ) → Prop) (T r : ℕ) (hvr : ValidRow p r)
    (hvn : ValidRow p (negRowQ p r))
    (hev : ∀ x, evalRow (p.L - 1) (decRow p (negRowQ p r)) x = - evalRow (p.L - 1) (decRow p r) x)
    (h1 : Good p G (cutRow p T (negRowQ p r))) (h2 : Good p G (cutRow p T r)) : Good p G T := by
  intro x hx hc
  by_cases hge : 0 ≤ evalRow (p.L - 1) (decRow p r) x
  · exact h2 x hx ((cellT_cut p hp T r hvr x).2 ⟨hc, hge⟩)
  · have : 0 ≤ evalRow (p.L - 1) (decRow p (negRowQ p r)) x := by
      rw [hev]; linarith [not_le.1 hge]
    exact h1 x hx ((cellT_cut p hp T _ hvn x).2 ⟨hc, this⟩)

lemma good_of_semH_nil (H : Hdr) (hH : HdrOK H) (U : List ℕ) (hC : CascOKOn H U) (p : Q.Par) (hL : p.L = H.nv + 1)
    (T : ℕ) (h : SemH H U p T []) : Good p (GoalW H) T := by
  intro x hx hc
  rcases h x hx hc with ⟨fs, hl, hf⟩ | ⟨T', hT', _⟩
  · have hnv : p.L - 1 = H.nv := by omega
    rw [hnv] at hf
    exact leaf_link H hH U hC fs hl x hf
  · simp at hT'

lemma run_0 (kp : KC2.Par) (tok : ℕ) (rest : List ℕ) (T K : ℕ) (stk Hh : List ℕ) (h : Nat.mod tok 8 = 0) :
    run kp (tok :: rest) T K stk Hh = caseLem kp tok (run kp rest) T K stk Hh := by
  unfold run; dsimp only; rw [h]; rfl

lemma run_1 (kp : KC2.Par) (tok : ℕ) (rest : List ℕ) (T K : ℕ) (stk Hh : List ℕ) (h : Nat.mod tok 8 = 1) :
    run kp (tok :: rest) T K stk Hh = caseCut kp tok (run kp rest) T K stk Hh := by
  unfold run; dsimp only; rw [h]; rfl

lemma run_2 (kp : KC2.Par) (tok : ℕ) (rest : List ℕ) (T K : ℕ) (stk Hh : List ℕ) (h : Nat.mod tok 8 = 2) :
    run kp (tok :: rest) T K stk Hh = caseLeaf kp tok rest (run kp rest) K stk Hh := by
  unfold run; dsimp only; rw [h]; rfl

lemma run_3 (kp : KC2.Par) (tok : ℕ) (rest : List ℕ) (T K : ℕ) (stk Hh : List ℕ) (h : 3 ≤ Nat.mod tok 8) :
    run kp (tok :: rest) T K stk Hh = caseHole rest (run kp rest) T stk Hh := by
  obtain ⟨m, hm⟩ : ∃ m, Nat.mod tok 8 = m + 3 := ⟨Nat.mod tok 8 - 3, by omega⟩
  unfold run; dsimp only; rw [hm]

lemma fin_true {rest Hh : List ℕ} (h : fin rest Hh = true) : rest = [] ∧ Hh = [] := by
  cases rest <;> cases Hh <;> first | exact ⟨rfl, rfl⟩ | exact absurd h Bool.false_ne_true

theorem run_sound (H : Hdr) (hH : HdrOK H) (U : List ℕ) (hC : CascOKOn H U) (p : Q.Par) (hp : PF p)
    (hL : p.L = H.nv + 1) (kp : KC2.Par) (hc : Compat kp p) (hleaf : LeafSound H U kp p) (toks : List ℕ) :
    ∀ (T K : ℕ) (stk Hh : List ℕ), run kp toks T K stk Hh = true → ValidT p T → KOK p T K → SOK p stk →
      (∀ h ∈ Hh, Good p (GoalW H) h) → Good p (GoalW H) T ∧ SGood p (GoalW H) stk := by
  induction toks with
  | nil =>
    intro T K stk Hh h
    have : run kp [] T K stk Hh = false := rfl
    rw [this] at h; exact absurd h Bool.false_ne_true
  | cons tok rest ih =>
    intro T K stk Hh h hT hK hS hHs
    -- the pop step, shared by the leaf and the hole case
    have popcase : ∀ H' : List ℕ, (∀ h ∈ H', Good p (GoalW H) h) → pop rest (run kp rest) stk H' = true →
        SGood p (GoalW H) stk := by
      intro H' hH' hp'
      match stk, hS, hp' with
      | [], _, _ => trivial
      | [_], hS', _ => exact hS'.elim
      | Tp :: Kp :: r2, hS', hp'' =>
        have hp3 : run kp rest Tp Kp r2 H' = true := hp''
        exact ih Tp Kp r2 H' hp3 hS'.1 hS'.2.1 hS'.2.2 hH'
    have hm : Nat.mod tok 8 = 0 ∨ Nat.mod tok 8 = 1 ∨ Nat.mod tok 8 = 2 ∨ 3 ≤ Nat.mod tok 8 := by
      show tok % 8 = 0 ∨ tok % 8 = 1 ∨ tok % 8 = 2 ∨ 3 ≤ tok % 8
      omega
    rcases hm with h0 | h1 | h2 | h3
    · -- lemma token
      rw [run_0 kp tok rest T K stk Hh h0] at h
      unfold caseLem at h
      obtain ⟨hb, h'⟩ := brec_true h
      have hb0 : fkBad kp T (Nat.mod (Nat.shiftRight tok 35) kp.XL) (Nat.shiftRight tok kp.S0) = 0 := Nat.eq_of_beq_eq_true hb
      exact ih T _ stk Hh h' hT (lem_step_ok kp p hp hc T K tok hT hK hb0) hS hHs
    · -- cut token
      rw [run_1 kp tok rest T K stk Hh h1] at h
      unfold caseCut at h
      obtain ⟨hb, h'⟩ := brec_true h
      have hco := cutOK_of_check kp p hp hc tok hb
      obtain ⟨hvr, hvn, hev⟩ := cut_valid p hp _ hco
      have hTf := validT_cut p hp T _ hT hvr
      have hKf := kok_cut_push p hp T K _ hvr hK
      have hTn := validT_cut p hp T _ hT hvn
      have hKn := kok_cut p hp T K _ hvn hK
      simp only [hc.hRS, hc.hXL, hc.hb2ones] at h'
      set r := Nat.shiftRight tok 35 with hr
      have h'' : run kp rest (cutRow p T (negRowQ p r)) K (cutRow p T r :: cutRow p K r :: stk) Hh = true := h'
      obtain ⟨g1, g2⟩ := ih _ K _ Hh h'' hTn hKn ⟨hTf, hKf, hS⟩ hHs
      exact ⟨good_split p hp _ T r hvr hvn hev g1 g2.1, g2.2⟩
    · -- leaf token
      rw [run_2 kp tok rest T K stk Hh h2] at h
      unfold caseLeaf at h
      obtain ⟨hb, h'⟩ := brec_true h
      have hb0 : leafBad kp K (Nat.shiftRight tok 35) = 0 := Nat.eq_of_beq_eq_true hb
      exact ⟨good_of_semH_nil H hH U hC p hL T (hleaf T K _ hT hK hb0), popcase Hh hHs h'⟩
    · -- hole token
      rw [run_3 kp tok rest T K stk Hh h3] at h
      unfold caseHole at h
      cases Hh with
      | nil => exact absurd h Bool.false_ne_true
      | cons hd H' =>
        obtain ⟨hb, h'⟩ := brec_true h
        have hTd : T = hd := Nat.eq_of_beq_eq_true hb
        subst hTd
        exact ⟨hHs T (List.mem_cons_self), popcase H' (fun x hx => hHs x (List.mem_cons_of_mem _ hx)) h'⟩

lemma xor_zero_eq {a b : ℕ} (h : Nat.xor a b = 0) : a = b := Nat.xor_eq_zero_iff.1 h

/-- the start-table check of KC2 (three masks OR-ed) gives the production `tableOKQ` (which also carries `parOK`, a per-item fact) -/
theorem tableOKQ_of_tableOK (kp : KC2.Par) (p : Q.Par) (hc : Compat kp p) (hpar : parOK p = true) (T n : ℕ)
    (h : tableOK kp T n = true) : tableOKQ p T n = true := by
  unfold tableOK at h
  obtain ⟨hb, hlt⟩ := brec_true h
  rw [hc.hX] at hb
  rw [hc.hX, hc.hhiG, hc.hB, hc.hXL] at hlt
  have hb0 := Nat.eq_of_beq_eq_true hlt
  obtain ⟨hl12, hx⟩ := lor_zero _ _ hb0
  obtain ⟨h1, h2⟩ := lor_zero _ _ hl12
  have h3 := xor_zero_eq hx
  unfold tableOKQ
  simp only [Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq]
  exact ⟨⟨⟨⟨hpar, Nat.blt_eq ▸ hb⟩, h1⟩, h2⟩, h3⟩

/-- THE CHUNK THEOREM OF KC2, conditional on the leaf obligation `LeafSound` -/
theorem chunk_closedKC (H : Hdr) (hH : HdrOK H) (U : List ℕ) (hC : CascOKOn H U) (p : Q.Par) (hp : PF p)
    (hL : p.L = H.nv + 1) (hpar : parOK p = true) (kp : KC2.Par) (hc : Compat kp p) (hleaf : LeafSound H U kp p)
    (toks : List ℕ) (T0 n0 : ℕ) (hs : List ℕ)
    (h : runChunkKC kp toks T0 n0 hs = true)
    (hch : ∀ T ∈ hs, Good p (GoalW H) T) : Good p (GoalW H) T0 := by
  unfold runChunkKC at h
  obtain ⟨htab, hrun⟩ := brec_true h
  have hT := tableOK_valid p hp T0 n0 (tableOKQ_of_tableOK kp p hc hpar T0 n0 htab)
  exact (run_sound H hH U hC p hp hL kp hc hleaf toks T0 0 [] hs hrun hT (kok_zero p T0) trivial hch).1

end KC2

#print axioms KC2.run_sound
#print axioms KC2.tableOKQ_of_tableOK
#print axioms KC2.chunk_closedKC
