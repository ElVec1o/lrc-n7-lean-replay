import Mathlib
import LRSpectrumFull.Delta5.N7.KC2.Compat

/-!
# N7.KC2.Cut: STEP 0, the cut token of KC2 is sound for an ARBITRARY literal row (KC2_IMPL, 2027-01-02)

The KC2 cut token carries the row `r = tok >>> 35` literally (no facet table).  The RD soundness proof of a cut (`walk_loop_soundDm`, tags 2 and 11)
uses the facet only through `ValidRow`, the negation identity, and the cut-mask bookkeeping `hcm`, which KC2 does not have.
`cut_valid` shows that the three checks KC2 makes (marker lane exactly 1, `rowOKQ r`, `rowOKQ (negRowQ r)`) give `ValidRow` of the row and of its
negation and the negation identity, for every natural number `r`.  `kok_cut_push` is the lemma-stack invariant for the side of the cut on which
KC2 also pushes `r` on `K`.
-/

namespace KC2
open Delta5.N7acc Delta5.N7acc.Q Delta5.N7acc.M1

/-- what the KC2 cut token checks about its literal row `r`, in production vocabulary -/
def CutOK (p : Q.Par) (r : ℕ) : Prop :=
  Nat.shiftRight r p.WL = 1 ∧ rowOKQ p r = true ∧ rowOKQ p (negRowQ p r) = true


lemma lor_zero (a b : ℕ) (h : Nat.lor a b = 0) : a = 0 ∧ b = 0 := by
  have h' : (a ||| b) = 0 := h
  constructor <;> apply Nat.eq_of_testBit_eq <;> intro i <;>
    · have := congrArg (fun z => Nat.testBit z i) h'
      simp only [Nat.testBit_or, Nat.zero_testBit, Bool.or_eq_false_iff] at this
      simp [this.1, this.2]

lemma hiG_lt (p : Q.Par) (hp : PF p) : p.hiG < p.XL := by
  have hB1 := base_gt_one p.W (by have := hp.hW; omega)
  rw [hp.hhiG, hp.hones, onesN_mul, hp.hXL]
  exact kron_lt hB1 p.L (fun _ => 2 ^ p.W - 2 ^ (p.BE + 1)) (fun _ _ => Nat.sub_lt (by positivity) (by positivity))

lemma land_mod_eq (n m x : ℕ) (hm : m < 2 ^ n) : (x % 2 ^ n) &&& m = x &&& m := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_and, Nat.testBit_mod_two_pow]
  by_cases hi : i < n
  · simp [hi]
  · have : m.testBit i = false := Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hm (Nat.pow_le_pow_right (by norm_num) (by omega)))
    simp [this]

lemma XL_eq_pow (p : Q.Par) (hp : PF p) : p.XL = 2 ^ p.WL := by
  rw [hp.hXL, hp.hWL, pow_mul]

/-- the boolean test of `caseCut` in `Defs` gives `CutOK` for the literal row `tok >>> 35` -/
theorem cutOK_of_check (kp : KC2.Par) (p : Q.Par) (hp : PF p) (hc : Compat kp p) (tok : ℕ)
    (h : Nat.beq (Nat.lor (Nat.lor (Nat.xor (Nat.shiftRight tok kp.S0) 1)
        (Nat.land (Nat.mod (Nat.shiftRight tok 35) kp.XL) kp.hiG))
        (Nat.land (Nat.sub kp.b2ones (Nat.mod (Nat.shiftRight tok 35) kp.XL)) kp.hiG)) 0 = true) :
    CutOK p (Nat.shiftRight tok 35) := by
  rw [Nat.beq_eq] at h
  rw [hc.hS0, hc.hXL, hc.hhiG, hc.hb2ones] at h
  have hl : ∀ a b : ℕ, Nat.lor a b = 0 → a = 0 ∧ b = 0 := fun a b hab => lor_zero a b hab
  obtain ⟨h12, h3⟩ := hl _ _ h
  obtain ⟨h1, h2⟩ := hl _ _ h12
  have hglt := hiG_lt p hp
  have hXE := XL_eq_pow p hp
  refine ⟨?_, ?_, ?_⟩
  · have h1' : (tok >>> (35 + p.WL)) ^^^ 1 = 0 := h1
    have := Nat.xor_eq_zero_iff.1 h1'
    rw [Nat.shiftRight_add] at this
    exact this
  · unfold rowOKQ
    rw [Nat.beq_eq]; exact h2
  · unfold rowOKQ negRowQ
    rw [Nat.beq_eq]
    have e : Nat.mod (Nat.add (Nat.sub p.b2ones (Nat.mod (Nat.shiftRight tok 35) p.XL)) p.XL) p.XL
        = Nat.mod (Nat.sub p.b2ones (Nat.mod (Nat.shiftRight tok 35) p.XL)) p.XL := by
      show (_ + p.XL) % p.XL = _ % p.XL
      exact Nat.add_mod_right _ _
    rw [e]
    show (_ % p.XL) &&& p.hiG = 0
    rw [hXE] at hglt ⊢
    rw [land_mod_eq _ _ _ hglt]
    rw [← hXE]
    exact h3

theorem cut_valid (p : Q.Par) (hp : PF p) (r : ℕ) (h : CutOK p r) :
    ValidRow p r ∧ ValidRow p (negRowQ p r) ∧
      ∀ x, evalRow (p.L - 1) (decRow p (negRowQ p r)) x = - evalRow (p.L - 1) (decRow p r) x := by
  obtain ⟨h1, h2, h3⟩ := h
  have hlan := rowOK_lanes p hp r h2
  have hXLpos : 0 < p.XL := by rw [hp.hXL]; positivity
  have hdiv : r / p.XL = 1 := by
    rw [shr_eq, hp.hWL] at h1
    rw [hp.hXL, ← pow_mul]
    exact h1
  have hr : r = r % p.XL + p.XL := by
    have := Nat.div_add_mod r p.XL
    rw [hdiv] at this; omega
  have hlow : ∀ l < p.L, dg (2 ^ p.W) (r % p.XL) l < 2 ^ (p.BE + 1) := by
    intro l hl
    have e : dg (2 ^ p.W) (r % p.XL) l = dg (2 ^ p.W) r l := by
      rw [hp.hXL]; exact dg_mod_pow _ _ _ _ (by positivity) hl
    rw [e]; exact hlan l hl
  have hvr : ValidRow p r := by
    rw [hr]; exact validRow_of_low p hp _ (Nat.mod_lt _ hXLpos) hlow
  obtain ⟨hvn, hev⟩ := negRow_sem p hp r hlan h3
  exact ⟨hvr, hvn, hev⟩

/-- stack invariant on the `f` side: KC2 pushes the cut row on `K` as well (it is a row of the new `T`) -/
theorem kok_cut_push (p : Q.Par) (hp : PF p) (T K r : ℕ) (hr : ValidRow p r) (hK : KOK p T K) :
    KOK p (cutRow p T r) (cutRow p K r) := by
  refine ⟨validT_cut p hp K r hK.1 hr, fun x hx hc => ?_⟩
  have hc' := (cellT_cut p hp T r hr x).1 hc
  exact (cellT_cut p hp K r hr x).2 ⟨hK.2 x hx hc'.1, hc'.2⟩

/-- the whole cut step: a checked literal row splits the cell; the two children are handled by the continuation hypotheses -/
theorem cut_step (H : Hdr) (U : List ℕ) (p : Q.Par) (hp : PF p) (T K r : ℕ) (hT : ValidT p T) (hK : KOK p T K)
    (h : CutOK p r) (hs1 hs2 : List ℕ)
    (h1 : SemH H U p (cutRow p T (negRowQ p r)) hs1) (h2 : SemH H U p (cutRow p T r) hs2) :
    SemH H U p T (hs1 ++ hs2) ∧ ValidT p (cutRow p T r) ∧ KOK p (cutRow p T r) (cutRow p K r) ∧
      ValidT p (cutRow p T (negRowQ p r)) ∧ KOK p (cutRow p T (negRowQ p r)) K := by
  obtain ⟨hvr, hvn, hev⟩ := cut_valid p hp r h
  exact ⟨semH_split H U p hp T r _ hvr hvn hev hs1 hs2 h1 h2, validT_cut p hp T r hT hvr,
    kok_cut_push p hp T K r hvr hK, validT_cut p hp T _ hT hvn, kok_cut p hp T K _ hvn hK⟩

end KC2

#print axioms KC2.cutOK_of_check
#print axioms KC2.cut_valid
#print axioms KC2.cut_step
