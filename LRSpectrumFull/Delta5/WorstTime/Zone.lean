/-
  WorstTime/Zone: a dimension-generic exact zone checker for covering by lap cells, and its
  soundness theorem.

  A zone is a matrix of bounds `z_a / z_b ≤ p/q` (or `<`), stored as a flat `List Bd` of size `n*n`
  (`n = d+1`, index 0 is the base runner, speed 1).  A certificate is a stream of naturals:
    `0`                                       the zone is empty (checked on the diagonal);
    `1 r m_1 .. m_d f (i j)^f child^f`        a lap cell `(r,m)`; for each of the `f` facets `(i,j)` in order
        the child "z_j/z_i < 1/L_ij" (strict) is checked recursively and the constraint z_i/z_j ≤ L_ij
        is added; at the end the remaining zone must lie inside the closed lap cell.
  Soundness needs only that every stored bound is valid; nothing about closure or minimality.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Tactic
import LRSpectrumFull.Delta5.WorstTime.Defs

open LonelyTime

namespace Delta5.WorstTime.Zone

/-- A bound `z_a / z_b ≤ p/q` (`<` if `s`); `p = 0` means "no bound". -/
structure Bd where
  p : ℕ
  q : ℕ
  s : Bool

def Bd.none : Bd := ⟨0, 1, false⟩

def Bd.sat (x y : ℝ) (b : Bd) : Prop :=
  b.p = 0 ∨ (0 < b.q ∧ (b.s = false → x * b.q ≤ b.p * y) ∧ (b.s = true → x * b.q < b.p * y))

/-- Weak form of a bound. -/
theorem Bd.sat_weak {x y : ℝ} {b : Bd} (h : b.sat x y) (hp : b.p ≠ 0) : 0 < b.q ∧ x * b.q ≤ b.p * y := by
  rcases h with h | ⟨hq, h1, h2⟩
  · exact absurd h hp
  · refine ⟨hq, ?_⟩
    cases hs : b.s
    · exact h1 hs
    · exact (h2 hs).le

theorem Bd.none_sat (x y : ℝ) : Bd.none.sat x y := Or.inl rfl

/-- Product of bounds, reduced by the gcd. -/
def mulB (a b : Bd) : Bd :=
  if a.p = 0 ∨ b.p = 0 then Bd.none
  else ⟨a.p * b.p / Nat.gcd (a.p * b.p) (a.q * b.q), a.q * b.q / Nat.gcd (a.p * b.p) (a.q * b.q), a.s || b.s⟩

theorem red_sat {x w : ℝ} {P Q : ℕ} {s : Bool} (hP : 0 < P) (hQ : 0 < Q)
    (h1 : s = false → x * Q ≤ P * w) (h2 : s = true → x * Q < P * w) :
    Bd.sat x w ⟨P / Nat.gcd P Q, Q / Nat.gcd P Q, s⟩ := by
  have hg : 0 < Nat.gcd P Q := Nat.gcd_pos_of_pos_left _ hP
  obtain ⟨P', hP'⟩ := Nat.gcd_dvd_left P Q
  obtain ⟨Q', hQ'⟩ := Nat.gcd_dvd_right P Q
  set g := Nat.gcd P Q with hgdef
  have e1 : P / g = P' := by rw [hP']; exact Nat.mul_div_cancel_left _ hg
  have e2 : Q / g = Q' := by rw [hQ']; exact Nat.mul_div_cancel_left _ hg
  have hg' : (0 : ℝ) < g := by exact_mod_cast hg
  have hP'0 : 0 < P' := by
    rcases Nat.eq_zero_or_pos P' with h | h
    · rw [h] at hP'; omega
    · exact h
  have hQ'0 : 0 < Q' := by
    rcases Nat.eq_zero_or_pos Q' with h | h
    · rw [h] at hQ'; omega
    · exact h
  show Bd.sat x w ⟨P / g, Q / g, s⟩
  rw [e1, e2]
  right
  refine ⟨hQ'0, fun hs => ?_, fun hs => ?_⟩
  · have h := h1 hs
    rw [hP', hQ'] at h
    push_cast at h
    show x * (Q' : ℝ) ≤ (P' : ℝ) * w
    nlinarith
  · have h := h2 hs
    rw [hP', hQ'] at h
    push_cast at h
    show x * (Q' : ℝ) < (P' : ℝ) * w
    nlinarith

theorem mulB_sat {x y w : ℝ} {a b : Bd} (ha : a.sat x y) (hb : b.sat y w) : (mulB a b).sat x w := by
  unfold mulB
  by_cases h : a.p = 0 ∨ b.p = 0
  · rw [if_pos h]; exact Bd.none_sat _ _
  · rw [if_neg h]
    push Not at h
    obtain ⟨hqa, ha1⟩ := Bd.sat_weak ha h.1
    obtain ⟨hqb, hb1⟩ := Bd.sat_weak hb h.2
    have hpa : 0 < a.p := Nat.pos_of_ne_zero h.1
    have hpb : 0 < b.p := Nat.pos_of_ne_zero h.2
    have hqa' : (0 : ℝ) < a.q := by exact_mod_cast hqa
    have hqb' : (0 : ℝ) < b.q := by exact_mod_cast hqb
    have hpa' : (0 : ℝ) < a.p := by exact_mod_cast hpa
    have hpb' : (0 : ℝ) < b.p := by exact_mod_cast hpb
    have ha2 : a.s = true → x * a.q < a.p * y := by
      intro hs; rcases ha with h' | ⟨_, _, h2⟩
      · exact absurd h' h.1
      · exact h2 hs
    have hb2 : b.s = true → y * b.q < b.p * w := by
      intro hs; rcases hb with h' | ⟨_, _, h2⟩
      · exact absurd h' h.2
      · exact h2 hs
    apply red_sat (Nat.mul_pos hpa hpb) (Nat.mul_pos hqa hqb)
    · intro hs
      have hsa : a.s = false := by cases hx : a.s <;> cases hy : b.s <;> simp_all
      have hsb : b.s = false := by cases hx : a.s <;> cases hy : b.s <;> simp_all
      push_cast
      calc x * (a.q * b.q : ℝ) = (x * a.q) * b.q := by ring
        _ ≤ (a.p * y) * b.q := mul_le_mul_of_nonneg_right ha1 hqb'.le
        _ = a.p * (y * b.q) := by ring
        _ ≤ a.p * (b.p * w) := mul_le_mul_of_nonneg_left hb1 hpa'.le
        _ = (a.p * b.p : ℝ) * w := by ring
    · intro hs
      push_cast
      have hor : a.s = true ∨ b.s = true := by
        cases hx : a.s <;> cases hy : b.s <;> simp_all
      rcases hor with hsa | hsb
      · have h3 := ha2 hsa
        calc x * (a.q * b.q : ℝ) = (x * a.q) * b.q := by ring
          _ < (a.p * y) * b.q := mul_lt_mul_of_pos_right h3 hqb'
          _ = a.p * (y * b.q) := by ring
          _ ≤ a.p * (b.p * w) := mul_le_mul_of_nonneg_left hb1 hpa'.le
          _ = (a.p * b.p : ℝ) * w := by ring
      · have h3 := hb2 hsb
        calc x * (a.q * b.q : ℝ) = (x * a.q) * b.q := by ring
          _ ≤ (a.p * y) * b.q := mul_le_mul_of_nonneg_right ha1 hqb'.le
          _ = a.p * (y * b.q) := by ring
          _ < a.p * (b.p * w) := mul_lt_mul_of_pos_left h3 hpa'
          _ = (a.p * b.p : ℝ) * w := by ring

/-- `a` is strictly tighter than `b`. -/
def lessB (a b : Bd) : Bool :=
  (a.p != 0) && ((b.p == 0) || decide (a.p * b.q < b.p * a.q) ||
    (decide (a.p * b.q = b.p * a.q) && a.s && !b.s))

def minB (a b : Bd) : Bd := if lessB a b then a else b

theorem minB_sat {x y : ℝ} {a b : Bd} (ha : a.sat x y) (hb : b.sat x y) : (minB a b).sat x y := by
  unfold minB
  split
  · exact ha
  · exact hb

/-! ### Matrices -/

def getB (n : ℕ) (M : List Bd) (a b : ℕ) : Bd := M.getD (b + a * n) Bd.none

/-- Strict continuation helpers: they force a value to normal form in the kernel (performance only;
`withNat_eq` etc. show they are the identity). -/
def withNat {α : Sort _} (n : ℕ) (k : ℕ → α) : α :=
  Nat.casesOn (motive := fun _ => α) n (k 0) (fun m => k (m + 1))

theorem withNat_eq {α : Sort _} (n : ℕ) (k : ℕ → α) : withNat n k = k n := by
  cases n <;> rfl

def withBool {α : Sort _} (b : Bool) (k : Bool → α) : α :=
  Bool.casesOn (motive := fun _ => α) b (k false) (k true)

theorem withBool_eq {α : Sort _} (b : Bool) (k : Bool → α) : withBool b k = k b := by
  cases b <;> rfl

def withBd {α : Sort _} (b : Bd) (k : Bd → α) : α :=
  withNat b.p fun p => withNat b.q fun q => withBool b.s fun s => k ⟨p, q, s⟩

theorem withBd_eq {α : Sort _} (b : Bd) (k : Bd → α) : withBd b k = k b := by
  cases b; simp only [withBd, withNat_eq, withBool_eq]

def smapAux (f : ℕ → Bd) : List ℕ → List Bd
  | [] => []
  | k :: ks => withBd (f k) fun e => e :: smapAux f ks

theorem smapAux_eq (f : ℕ → Bd) (l : List ℕ) : smapAux f l = l.map f := by
  induction l with
  | nil => rfl
  | cons k ks ih => simp only [smapAux, withBd_eq, List.map_cons, ih]

def buildM (n : ℕ) (f : ℕ → ℕ → Bd) : List Bd :=
  smapAux (fun k => f (k / n) (k % n)) (List.range (n * n))

theorem getB_build {n a b : ℕ} (f : ℕ → ℕ → Bd) (ha : a < n) (hb : b < n) :
    getB n (buildM n f) a b = f a b := by
  unfold getB buildM
  rw [smapAux_eq]
  have hn : 0 < n := by omega
  have hlt : b + a * n < n * n := by nlinarith
  have e1 : (b + a * n) / n = a := by
    rw [Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt hb, zero_add]
  have e2 : (b + a * n) % n = b := by
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb]
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hlt]
  simp [e1, e2]

def Valid (n : ℕ) (z : ℕ → ℝ) (M : List Bd) : Prop :=
  ∀ a b, a < n → b < n → (getB n M a b).sat (z a) (z b)

def addE (n : ℕ) (M : List Bd) (i j : ℕ) (c : Bd) : List Bd :=
  buildM n fun a b => minB (getB n M a b) (mulB (mulB (getB n M a i) c) (getB n M j b))

theorem addE_valid {n : ℕ} {z : ℕ → ℝ} {M : List Bd} {i j : ℕ} {c : Bd} (hi : i < n) (hj : j < n)
    (hV : Valid n z M) (hc : c.sat (z i) (z j)) : Valid n z (addE n M i j c) := by
  intro a b ha hb
  unfold addE
  rw [getB_build _ ha hb]
  exact minB_sat (hV a b ha hb) (mulB_sat (mulB_sat (hV a i ha hi) hc) (hV j b hj hb))

def idM (n : ℕ) : List Bd := buildM n fun a b => if a = b then ⟨1, 1, false⟩ else Bd.none

theorem idM_valid {n : ℕ} (z : ℕ → ℝ) : Valid n z (idM n) := by
  intro a b ha hb
  unfold idM
  rw [getB_build _ ha hb]
  by_cases h : a = b
  · subst h; simp only [if_true]; right; refine ⟨by norm_num, ?_, ?_⟩ <;> intro hs <;> simp_all
  · simp only [if_neg h]; exact Bd.none_sat _ _

/-- Region constraint `z_i ≤ (p/q) z_j`. -/
structure Con where
  i : ℕ
  j : ℕ
  p : ℕ
  q : ℕ

def regM (n : ℕ) (reg : List Con) : List Bd :=
  reg.foldl (fun M c => addE n M c.i c.j ⟨c.p, c.q, false⟩) (idM n)

theorem regM_valid {n : ℕ} {z : ℕ → ℝ} (reg : List Con)
    (h : ∀ c ∈ reg, c.i < n ∧ c.j < n ∧ 0 < c.q ∧ z c.i * c.q ≤ c.p * z c.j) :
    Valid n z (regM n reg) := by
  unfold regM
  suffices H : ∀ (reg : List Con) (M : List Bd), Valid n z M →
      (∀ c ∈ reg, c.i < n ∧ c.j < n ∧ 0 < c.q ∧ z c.i * c.q ≤ c.p * z c.j) →
      Valid n z (reg.foldl (fun M c => addE n M c.i c.j ⟨c.p, c.q, false⟩) M) from
    H reg _ (idM_valid z) h
  intro reg
  induction reg with
  | nil => intro M hM _; exact hM
  | cons c cs ih =>
    intro M hM hc
    simp only [List.foldl_cons]
    apply ih
    · obtain ⟨h1, h2, h3, h4⟩ := hc c (by simp)
      apply addE_valid h1 h2 hM
      right
      exact ⟨h3, fun _ => h4, fun hs => by simp at hs⟩
    · intro c' hc'; exact hc c' (by simp [hc'])

/-! ### Emptiness and leaf test -/

def badDiag (b : Bd) : Bool := (b.p != 0) && (decide (b.p < b.q) || (decide (b.p = b.q) && b.s))

def emptyB (n : ℕ) (M : List Bd) : Bool := (List.range n).any fun a => badDiag (getB n M a a)

theorem emptyB_sound {n : ℕ} {z : ℕ → ℝ} {M : List Bd} (hV : Valid n z M)
    (hpos : ∀ a < n, 0 < z a) (h : emptyB n M = true) : False := by
  unfold emptyB at h
  rw [List.any_eq_true] at h
  obtain ⟨a, ha, hbad⟩ := h
  rw [List.mem_range] at ha
  have hs := hV a a ha ha
  set b := getB n M a a with hb
  unfold badDiag at hbad
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.or_eq_true, decide_eq_true_eq] at hbad
  obtain ⟨hp, hcase⟩ := hbad
  obtain ⟨hq, h1, h2⟩ : 0 < b.q ∧ (b.s = false → z a * b.q ≤ b.p * z a) ∧ (b.s = true → z a * b.q < b.p * z a) := by
    rcases hs with h | h
    · exact absurd h hp
    · exact h
  have hza := hpos a ha
  rcases hcase with hlt | ⟨heq, hsb⟩
  · have hw := (Bd.sat_weak hs hp).2
    have hlt' : (b.p : ℝ) < b.q := by exact_mod_cast hlt
    nlinarith
  · have := h2 hsb
    rw [heq] at this
    nlinarith

structure Params where
  d : ℕ
  D : ℕ
  P : ℕ
  rounds : ℕ
  hn : ℕ
  hd : ℕ
  reg : List Con

def Params.n (pr : Params) : ℕ := pr.d + 1

/-- Well-formedness of the parameters (level `P/D ≤ 1/2`, horizon `hn/hd` in the last window). -/
def Params.Ok (pr : Params) : Prop :=
  0 < pr.P ∧ 2 * pr.P ≤ pr.D ∧ 0 < pr.hd ∧ 0 < pr.rounds ∧
  pr.hd * (pr.D * (pr.rounds - 1) + pr.P) ≤ pr.hn * pr.D ∧ pr.hn * pr.D ≤ pr.hd * (pr.D * pr.rounds - pr.P)

def cellB (pr : Params) (key : List ℕ) (i j : ℕ) : Bd :=
  if i = 0 ∧ key.headD 0 + 1 = pr.rounds then
    ⟨pr.hn * pr.D, pr.hd * (pr.D * key.getD j 0 + pr.P), false⟩
  else ⟨pr.D * (key.getD i 0 + 1) - pr.P, pr.D * key.getD j 0 + pr.P, false⟩

def leB (a b : Bd) : Bool := (a.p != 0) && decide (a.p * b.q ≤ b.p * a.q)

def leafOK (pr : Params) (key : List ℕ) (M : List Bd) : Bool :=
  (List.range pr.n).all fun i => (List.range pr.n).all fun j =>
    decide (i = j) || leB (getB pr.n M i j) (cellB pr key i j)

/-! ### The real-number cell lemma -/

theorem cell_exists {n : ℕ} (hn : 0 < n) (z lo up : ℕ → ℝ) (hz : ∀ a < n, 0 < z a)
    (hlu : ∀ i < n, lo i ≤ up i)
    (hc : ∀ i < n, ∀ j < n, i ≠ j → z i * lo j ≤ up i * z j) :
    ∃ t : ℝ, ∀ i < n, lo i ≤ t * z i ∧ t * z i ≤ up i := by
  obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image (Finset.range n) (fun j => lo j / z j)
    ⟨0, Finset.mem_range.2 hn⟩
  rw [Finset.mem_range] at hj
  refine ⟨lo j / z j, fun i hi => ?_⟩
  have hzi := hz i hi
  have hzj := hz j hj
  constructor
  · have := hmax i (Finset.mem_range.2 hi)
    rw [div_le_div_iff₀ hzi hzj] at this
    have h2 : lo i / z i ≤ lo j / z j := by
      rw [div_le_div_iff₀ hzi hzj]; exact this
    rwa [div_le_iff₀ hzi] at h2
  · by_cases hij : i = j
    · subst hij
      have : lo i / z i * z i = lo i := div_mul_cancel₀ _ hzi.ne'
      rw [this]; exact hlu i hi
    · have h := hc i hi j hj hij
      calc lo j / z j * z i = z i * lo j / z j := by ring
        _ ≤ up i := by rw [div_le_iff₀ hzj]; linarith

end Delta5.WorstTime.Zone
