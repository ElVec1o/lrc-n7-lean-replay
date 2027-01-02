import Mathlib
import LRSpectrumFull.Delta5.N7.KC2.Rows4

/-!
# N7.KC2.Rows5: `jvPos` against the production `jfPos` / `valPos` (KC2_IMPL round 2, 2027-01-02)
-/

namespace KC2
open Delta5.N7acc Delta5.N7acc.Q Delta5.N7acc.M1

lemma rec_acc {α : Type} (base : ℕ → α) (term : ℕ → ℕ) (n : ℕ) : ∀ v : ℕ,
    Nat.rec (motive := fun _ => ℕ → α) base (fun q ih v => ih (Nat.add v (term q))) n v
      = base (v + ∑ q ∈ Finset.range n, term q) := by
  induction n with
  | zero => intro v; simp
  | succ n ih =>
    intro v
    show Nat.rec (motive := fun _ => ℕ → α) base (fun q ih v => ih (Nat.add v (term q))) n (Nat.add v (term n)) = _
    rw [ih, Finset.sum_range_succ]
    congr 1
    simp only [Nat.add_eq]; ring

lemma rec_acc2 {α : Type} (base : ℕ → ℕ → α) (tj gq : ℕ → ℕ) (n : ℕ) : ∀ jf bad : ℕ, ∃ g : ℕ,
    Nat.rec (motive := fun _ => ℕ → ℕ → α) base
      (fun q ih jf bad => ih (Nat.add jf (tj q)) (Nat.lor bad (gq q))) n jf bad
      = base (jf + ∑ q ∈ Finset.range n, tj q) (Nat.lor bad g) ∧ (g = 0 → ∀ q < n, gq q = 0) := by
  induction n with
  | zero =>
    intro jf bad
    refine ⟨0, ?_, fun _ q hq => absurd hq (Nat.not_lt_zero _)⟩
    simp
  | succ n ih =>
    intro jf bad
    obtain ⟨g', h1, h2⟩ := ih (Nat.add jf (tj n)) (Nat.lor bad (gq n))
    refine ⟨Nat.lor (gq n) g', ?_, ?_⟩
    · show Nat.rec (motive := fun _ => ℕ → ℕ → α) base
        (fun q ih jf bad => ih (Nat.add jf (tj q)) (Nat.lor bad (gq q))) n (Nat.add jf (tj n)) (Nat.lor bad (gq n)) = _
      rw [h1, Finset.sum_range_succ, lor_assoc']
      congr 1
      simp only [Nat.add_eq]; ring
    · intro hg q hq
      obtain ⟨hg1, hg2⟩ := lor_zero _ _ hg
      rcases Nat.lt_succ_iff_lt_or_eq.1 hq with hlt | heq
      · exact h2 hg2 q hlt
      · rw [heq]; exact hg1

lemma dN_eq (bid q : ℕ) : Nat.mod (Nat.shiftRight bid (Nat.mul 2 q)) 4 = dN bid q := by
  unfold dN
  rw [shr_eq]
  have : (4 : ℕ) ^ q = 2 ^ (2 * q) := by rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
  rw [this]
  rfl

lemma jfPos_sum (q : Q.Par) (bid k : ℕ) : ∀ m, jfPos q bid k m =
    ∑ t ∈ Finset.range m, (2 * dN bid t * unitQ q (rhoI (k + 2 + t))) := by
  intro m
  induction m with
  | zero => rfl
  | succ m ih => rw [jfPos_succ, Finset.sum_range_succ, ih]

lemma valPos_sum (q : Q.Par) (sc bid k jf : ℕ) : ∀ m, valPos q sc bid k jf m =
    ∑ t ∈ Finset.range m, Nat.shiftLeft
        (Nat.add (Nat.sub (Nat.add q.bones (Nat.mul (Nat.mul sc (Nat.mod (Nat.div bid (Nat.pow 4 t)) 4)) (unitQ q (rhoI (k + 2 + t))))) jf) q.XL)
        (Nat.mul q.RS t) := by
  intro m
  induction m with
  | zero => rfl
  | succ m ih => rw [valPos_succ, Finset.sum_range_succ, ← ih]; rfl

def tjP (kp : KC2.Par) (k bid q : ℕ) : ℕ :=
  Nat.shiftLeft (Nat.mul 2 (Nat.mod (Nat.shiftRight bid (Nat.mul 2 q)) 4)) (Nat.mul kp.W (Nat.add (Nat.succ k) q))

def gqP (bid q : ℕ) : ℕ := Nat.sub 1 (Nat.mod (Nat.shiftRight bid (Nat.mul 2 q)) 4)

def vtP (kp : KC2.Par) (k bid jf q : ℕ) : ℕ :=
  Nat.shiftLeft (Nat.sub (Nat.add kp.Z (Nat.shiftLeft (Nat.mul kp.sc (Nat.mod (Nat.shiftRight bid (Nat.mul 2 q)) 4))
    (Nat.mul kp.W (Nat.add (Nat.succ k) q)))) jf) (Nat.mul kp.RS q)

lemma jvPos_spec (kp : KC2.Par) (K AS BS k w nA nB bid cnt CUR bad : ℕ) :
    ∃ g, jvPos kp K AS BS k w nA nB bid cnt CUR bad =
      rowsStart kp K AS BS k w nA nB CUR (∑ q ∈ Finset.range cnt, tjP kp k bid q)
        (∑ q ∈ Finset.range cnt, vtP kp k bid (∑ q ∈ Finset.range cnt, tjP kp k bid q) q) cnt (Nat.lor bad g) ∧
      (g = 0 → ∀ i < cnt, gqP bid i = 0) := by
  obtain ⟨g, hg1, hg2⟩ := rec_acc2 (α := ℕ)
    (fun jf bad => Nat.rec (motive := fun _ => ℕ → ℕ) (fun VT => rowsStart kp K AS BS k w nA nB CUR jf VT cnt bad)
      (fun q' ih VT => ih (Nat.add VT (vtP kp k bid jf q'))) cnt 0)
    (tjP kp k bid) (gqP bid) cnt 0 bad
  refine ⟨g, ?_, hg2⟩
  have h1 : jvPos kp K AS BS k w nA nB bid cnt CUR bad =
      Nat.rec (motive := fun _ => ℕ → ℕ → ℕ)
        (fun jf bad => Nat.rec (motive := fun _ => ℕ → ℕ) (fun VT => rowsStart kp K AS BS k w nA nB CUR jf VT cnt bad)
          (fun q' ih VT => ih (Nat.add VT (vtP kp k bid jf q'))) cnt 0)
        (fun q ih jf bad => ih (Nat.add jf (tjP kp k bid q)) (Nat.lor bad (gqP bid q))) cnt 0 bad := rfl
  rw [h1, hg1]
  show Nat.rec (motive := fun _ => ℕ → ℕ) (fun VT => rowsStart kp K AS BS k w nA nB CUR (0 + ∑ q ∈ Finset.range cnt, tjP kp k bid q) VT cnt
      (Nat.lor bad g))
      (fun q' ih VT => ih (Nat.add VT (vtP kp k bid (0 + ∑ q ∈ Finset.range cnt, tjP kp k bid q) q'))) cnt 0 = _
  rw [rec_acc (fun VT => rowsStart kp K AS BS k w nA nB CUR (0 + ∑ q ∈ Finset.range cnt, tjP kp k bid q) VT cnt (Nat.lor bad g))
    (fun q' => vtP kp k bid (0 + ∑ q ∈ Finset.range cnt, tjP kp k bid q) q') cnt 0]
  simp only [Nat.zero_add]

/-- the jump form of KC2 is the production `jfPos` -/
lemma tj_sum (kp : KC2.Par) (q : Q.Par) (hc : Compat kp q) (k bid cnt : ℕ) :
    ∑ t ∈ Finset.range cnt, tjP kp k bid t = jfPos q bid k cnt := by
  rw [jfPos_sum]
  apply Finset.sum_congr rfl
  intro t _
  unfold tjP
  rw [hc.hW, shl_unit, dN_eq]
  have : rhoI (k + 2 + t) = Nat.succ k + t := by unfold rhoI; omega
  rw [this]
  rfl

lemma sub_aux (B XL x jf : ℕ) (h : jf ≤ B) : Nat.sub (Nat.add (Nat.add B XL) x) jf = Nat.add (Nat.sub (Nat.add B x) jf) XL := by
  simp only [Nat.sub_eq, Nat.add_eq]; omega

lemma vt_sum (kp : KC2.Par) (q : Q.Par) (hc : Compat kp q) (sN k bid cnt jf : ℕ) (hsN : kp.sc = sN) (hjf : jf ≤ q.bones) :
    ∑ t ∈ Finset.range cnt, vtP kp k bid jf t = valPos q sN bid k jf cnt := by
  rw [valPos_sum]
  apply Finset.sum_congr rfl
  intro t _
  unfold vtP
  rw [hc.hZ, hc.hW, hc.hRS, shl_unit, hsN, dN_eq]
  have e : rhoI (k + 2 + t) = Nat.succ k + t := by unfold rhoI; omega
  have e2 : Nat.mod (Nat.div bid (Nat.pow 4 t)) 4 = dN bid t := rfl
  rw [e2, e]
  congr 1
  exact sub_aux _ _ _ _ hjf

end KC2
