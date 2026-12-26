import LRSpectrumFull.Delta5.K6.Fast.Core

/-!
# Delta5.K6.Fast.NA: integer-coordinate states for the K = 6 walker (LEAN_K6TOK, 2026-12-26)

Every box end and base end of a `hk6mchk` certificate is dyadic (roots are integers or halves, then bisection
and the doubling `U`).  Here a coordinate is a natural number `x` standing for `x / SC` with `SC = 2^100`
(`tq x`); the splits are the Opus seat's `uSplit, s0Split, gSplit, bSplit, gchSplit` on `ℕ`, with a parity test
at every bisection (the split is `none` if `(p+q)` is odd, so `SC` bounds the bisection depth, not soundness).
`toK` maps an integer state to the rational state of `Delta5.K6.Frame`, and `nSplit_toK` says that `nSplit`
commutes with `kSplit` through `toK`.  Hence `nFrame` (states `NSt`, meaning `KSem (toK s)`) is a frame, and the
integer leaves of `NB`/`NC` only have to imply the rational leaves.
-/

open CoveringAtInfinity Delta5.Plan.All Delta5.K6

namespace Delta5.K6.Fast

/-- common denominator of all coordinates -/
def SC : ℕ := 2 ^ 100

lemma SC_pos : 0 < SC := by unfold SC; positivity

lemma SC_posQ : (0 : ℚ) < (SC : ℚ) := by exact_mod_cast SC_pos

/-- the rational a natural coordinate stands for -/
def tq (x : ℕ) : ℚ := (x : ℚ) / (SC : ℚ)

lemma tq_zero : tq 0 = 0 := by simp [tq]

lemma tq_le {x y : ℕ} : tq x ≤ tq y ↔ x ≤ y := by
  unfold tq
  rw [div_le_div_iff_of_pos_right SC_posQ]
  exact Nat.cast_le

lemma tq_lt {x y : ℕ} : tq x < tq y ↔ x < y := by
  rw [← not_le, ← not_le, tq_le]

lemma tq_max (x y : ℕ) : tq (max x y) = max (tq x) (tq y) := by
  rcases le_total x y with h | h
  · rw [max_eq_right h, max_eq_right (tq_le.2 h)]
  · rw [max_eq_left h, max_eq_left (tq_le.2 h)]

lemma tq_mul_two (x : ℕ) : tq (2 * x) = 2 * tq x := by
  unfold tq; push_cast; ring

/-- `(x + y) / 2` as a rational, when `x + y` is even -/
lemma tq_half {x y : ℕ} (h : (x + y) % 2 = 0) : tq ((x + y) / 2) = half (tq x) (tq y) := by
  obtain ⟨k, hk⟩ : ∃ k, x + y = 2 * k := ⟨(x + y) / 2, by omega⟩
  have e : (x + y) / 2 = k := by omega
  rw [e]
  have hq : (x : ℚ) + y = 2 * k := by exact_mod_cast hk
  unfold tq half
  rw [← add_div, hq]
  ring

def bq (c : ℕ × ℕ) : ℚ × ℚ := (tq c.1, tq c.2)

def lastLoN : ℕ → List (ℕ × ℕ) → ℕ
  | m, [] => m
  | m, c :: cs => lastLoN (max m c.1) cs

lemma lastLo_map : ∀ (bs : List (ℕ × ℕ)) (m : ℕ), lastLoAux (tq m) (bs.map bq) = tq (lastLoN m bs)
  | [], m => by simp [lastLoAux, lastLoN]
  | c :: cs, m => by
    simp only [List.map_cons, lastLoAux, lastLoN, bq, ← tq_max]
    exact lastLo_map cs _

def cc0N (bs : List (ℕ × ℕ)) (c : ℕ) : ℕ := max c (lastLoN 0 bs)

lemma cc0_map (bs : List (ℕ × ℕ)) (c : ℕ) : cc0 (bs.map bq) (tq c) = tq (cc0N bs c) := by
  have := lastLo_map bs 0
  rw [tq_zero] at this
  unfold cc0 cc0N
  rw [this, tq_max]

def clampN : ℕ → List (ℕ × ℕ) → List (ℕ × ℕ)
  | _, [] => []
  | m, c :: cs => (max m c.1, c.2) :: clampN (max m c.1) cs

lemma clampAux_map : ∀ (bs : List (ℕ × ℕ)) (m : ℕ), clampAux (tq m) (bs.map bq) = (clampN m bs).map bq
  | [], m => by simp [clampAux, clampN]
  | c :: cs, m => by
    simp only [List.map_cons, clampAux, clampN, bq, ← tq_max]
    rw [clampAux_map cs]

lemma clamp_map (bs : List (ℕ × ℕ)) : clamp (bs.map bq) = (clampN 0 bs).map bq := by
  unfold clamp
  rw [← tq_zero]
  exact clampAux_map bs 0

/-! ## states -/

inductive NBase where
  | bd (c0 c1 : ℕ)
  | ub (c0 : ℕ)
  | no
  deriving DecidableEq

def toBase : NBase → Base
  | .bd a b => .bd (tq a) (tq b)
  | .ub a => .ub (tq a)
  | .no => .no

inductive NSt where
  | node (bs : List (ℕ × ℕ)) (b : NBase)
  | gch (bs : List (ℕ × ℕ)) (p q : ℕ) (r : ℕ)
  deriving DecidableEq

def toK : NSt → KSt
  | .node bs b => .node (bs.map bq) (toBase b)
  | .gch bs p q r => .gch (bs.map bq) (tq p) (tq q) r

def ngbase (a r q : ℕ) : NBase := if a + r = 7 then .no else .ub q

lemma toBase_ngbase (a r q : ℕ) : toBase (ngbase a r q) = gbase a r (tq q) := by
  unfold ngbase gbase
  split_ifs <;> rfl

/-! ## splits -/

def nuSplit (bs : List (ℕ × ℕ)) : NBase → Option (NSt × NSt)
  | .ub c => some (.node bs (.bd c (2 * cc0N bs c)), .node bs (.ub (2 * cc0N bs c)))
  | _ => none

def ns0Split (bs : List (ℕ × ℕ)) : NBase → Option (NSt × NSt)
  | .bd p q => if (p + q) % 2 = 0 then
      some (.node bs (.bd p ((p + q) / 2)), .node bs (.bd ((p + q) / 2) q)) else none
  | _ => none

def ngSplit (bs : List (ℕ × ℕ)) : NBase → Option (NSt × NSt)
  | .bd p q => if bs.length < 7 then
      some (.node (bs ++ List.replicate 1 (p, q)) (ngbase bs.length 1 q), .gch bs p q 2) else none
  | _ => none

def nbSplit (bs : List (ℕ × ℕ)) (b : NBase) (k : ℕ) : Option (NSt × NSt) :=
  match bs[k]? with
  | some x => if (x.1 + x.2) % 2 = 0 then
      some (.node (bs.set k (x.1, (x.1 + x.2) / 2)) b, .node (bs.set k ((x.1 + x.2) / 2, x.2)) b) else none
  | none => none

def nnodeSplit (bs : List (ℕ × ℕ)) (b : NBase) : ℕ → Option (NSt × NSt)
  | 0 => nuSplit bs b
  | 1 => ns0Split bs b
  | 2 => ngSplit bs b
  | k + 3 => nbSplit bs b k

def ngchSplit (bs : List (ℕ × ℕ)) (p q : ℕ) (r : ℕ) : Option (NSt × NSt) :=
  if bs.length + r ≤ 7 then
    some (.node (bs ++ List.replicate r (p, q)) (ngbase bs.length r q), .gch bs p q (r + 1)) else none

def nSplit : NSt → ℕ → Option (NSt × NSt)
  | .node bs b, k => nnodeSplit bs b k
  | .gch bs p q r, _ => ngchSplit bs p q r

theorem nSplit_toK (s : NSt) (k : ℕ) (l r : NSt) (h : nSplit s k = some (l, r)) :
    kSplit (toK s) k = some (toK l, toK r) := by
  cases s with
  | gch bs p q r' =>
    simp only [nSplit, ngchSplit] at h
    split_ifs at h with h7
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [toK, kSplit, gchSplit, h7, toBase_ngbase, bq]
  | node bs b =>
    simp only [nSplit] at h
    match k, h with
    | 0, h =>
      cases b with
      | ub c =>
        simp only [nnodeSplit, nuSplit, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have e := cc0_map bs c
        simp [toK, kSplit, nodeSplit, uSplit, toBase, e, tq_mul_two]
      | bd _ _ => simp [nnodeSplit, nuSplit] at h
      | no => simp [nnodeSplit, nuSplit] at h
    | 1, h =>
      cases b with
      | bd p q =>
        simp only [nnodeSplit, ns0Split] at h
        split_ifs at h with he
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        simp [toK, kSplit, nodeSplit, s0Split, toBase, tq_half he]
      | ub _ => simp [nnodeSplit, ns0Split] at h
      | no => simp [nnodeSplit, ns0Split] at h
    | 2, h =>
      cases b with
      | bd p q =>
        simp only [nnodeSplit, ngSplit] at h
        split_ifs at h with h7
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have e1 : toBase (.bd p q) = .bd (tq p) (tq q) := rfl
        simp [toK, kSplit, nodeSplit, gSplit, e1, h7, toBase_ngbase, bq]
      | ub _ => simp [nnodeSplit, ngSplit] at h
      | no => simp [nnodeSplit, ngSplit] at h
    | k + 3, h =>
      simp only [nnodeSplit, nbSplit] at h
      cases hx : bs[k]? with
      | none => rw [hx] at h; simp at h
      | some x =>
        rw [hx] at h
        simp only at h
        split_ifs at h with he
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have hx' : (bs.map bq)[k]? = some (bq x) := by simp [hx]
        simp [toK, kSplit, nodeSplit, bSplit, hx', bq, tq_half he]

/-- the integer frame -/
def nFrame : Frame where
  St := NSt
  deq := inferInstance
  Sem := fun s => KSem (toK s)
  split := nSplit
  split_sound := fun s p a b h ha hb => kSplit_sound (toK s) p (toK a) (toK b) (nSplit_toK s p a b h) ha hb

/-- hole bookkeeping -/
def NAllSem : List NSt → Prop
  | [] => True
  | x :: xs => KSem (toK x) ∧ NAllSem xs

theorem NAllSem.all {l : List NSt} (h : NAllSem l) : ∀ x ∈ l, KSem (toK x) := by
  induction l with
  | nil => intro x hx; simp at hx
  | cons y ys ih =>
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact h.1
    · exact ih h.2 x hx

end Delta5.K6.Fast
