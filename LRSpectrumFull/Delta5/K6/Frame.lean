import LRSpectrumFull.Delta5.Plan.All.Frame
import LRSpectrumFull.Delta5.New.A.ThreeFree

/-!
# Delta5.K6.Frame: the K = 6 hierarchy frame of the `hk6mchk` certificates (LEAN_K6LEAVES, 2026-12-26)

An instance of the generic walker `Delta5.Plan.All.Frame` for the certificate trees of
ROUND7/K6_MULTI (`src/hk6mchk.rs`, itself `K6_ROUTE_C/src/hk6gchk.rs` plus the M/N leaves).

* Speeds `z : ℕ → ℝ`, monotone and nonnegative; only `z 0, …, z 6` matter (`Lonely`).
* A node `KSt.node bs b`: the first `a = bs.length` speeds lie in the boxes `bs` (one box per speed: the
  checker's shared boxes `(lo, hi, r)` are stored as `r` equal entries), and the next speed `z a` satisfies the
  base condition `b` (`bd c0 c1`: `c0 ≤ z a ≤ c1`; `ub c0`: `c0 ≤ z a`; `no`: nothing).
* `KSt.gch bs p q r`: the tail of a group descent `G` (children `r, r+1, …, 7 - a`).
* Splits (payload): `0` = `U` (unbounded base doubled at `2 · cc0`), `1` = `S 0` (base bisected),
  `2` = `G` (first child and the chain tail), `k + 3` = bisect box `k` (expanded index).
  On a `gch` state any payload is the next chain step.
-/

open CoveringAtInfinity Delta5.Plan.All Delta5.New.A

namespace Delta5.K6

/-- `t ∈ R = [1/9, 8/9] ∪ [10/9, 17/9]` (two rounds, δ = 1/9). -/
def InR (t : ℝ) : Prop := (1 / 9 ≤ t ∧ t ≤ 8 / 9) ∨ (10 / 9 ≤ t ∧ t ≤ 17 / 9)

/-- the clock (via `InR`) and the seven speeds `z 0, …, z 6` are all good at one time. -/
def Lonely (z : ℕ → ℝ) : Prop := ∃ t, InR t ∧ ∀ j, j < 7 → 1 / 9 ≤ nd (t * z j)

/-- `z i, z (i+1), …` lie in the listed boxes. -/
def InB (z : ℕ → ℝ) : ℕ → List (ℚ × ℚ) → Prop
  | _, [] => True
  | i, c :: cs => ((c.1 : ℝ) ≤ z i ∧ z i ≤ (c.2 : ℝ)) ∧ InB z (i + 1) cs

inductive Base where
  | bd (c0 c1 : ℚ)
  | ub (c0 : ℚ)
  | no
  deriving DecidableEq

def Base.ok : Base → ℝ → Prop
  | .bd c0 c1, x => (c0 : ℝ) ≤ x ∧ x ≤ (c1 : ℝ)
  | .ub c0, x => (c0 : ℝ) ≤ x
  | .no, _ => True

/-- meaning of a node -/
def NodeSem (bs : List (ℚ × ℚ)) (b : Base) : Prop :=
  ∀ z : ℕ → ℝ, Monotone z → (∀ i, 0 ≤ z i) → InB z 0 bs → b.ok (z bs.length) → Lonely z

/-- base of the `r`-th child of a group descent at level `a` -/
def gbase (a r : ℕ) (q : ℚ) : Base := if a + r = 7 then .no else .ub q

inductive KSt where
  | node (bs : List (ℚ × ℚ)) (b : Base)
  | gch (bs : List (ℚ × ℚ)) (p q : ℚ) (r : ℕ)
  deriving DecidableEq

def KSem : KSt → Prop
  | .node bs b => NodeSem bs b
  | .gch bs p q r => ∀ s, r ≤ s → bs.length + s ≤ 7 →
      NodeSem (bs ++ List.replicate s (p, q)) (gbase bs.length s q)

/-! ## monotone clamping of the lower box ends (the checker's `yc`) -/

def clampAux : ℚ → List (ℚ × ℚ) → List (ℚ × ℚ)
  | _, [] => []
  | m, c :: cs => (max m c.1, c.2) :: clampAux (max m c.1) cs

def clamp (bs : List (ℚ × ℚ)) : List (ℚ × ℚ) := clampAux 0 bs

def lastLoAux : ℚ → List (ℚ × ℚ) → ℚ
  | m, [] => m
  | m, c :: cs => lastLoAux (max m c.1) cs

/-- the checker's `cc0 = max(c0, lo_last)` -/
def cc0 (bs : List (ℚ × ℚ)) (c : ℚ) : ℚ := max c (lastLoAux 0 bs)

lemma clampAux_length : ∀ (m : ℚ) (bs : List (ℚ × ℚ)), (clampAux m bs).length = bs.length
  | _, [] => rfl
  | m, c :: cs => by simp [clampAux, clampAux_length _ cs]

lemma clampAux_InB {z : ℕ → ℝ} (hz : Monotone z) :
    ∀ (bs : List (ℚ × ℚ)) (m : ℚ) (i : ℕ), (m : ℝ) ≤ z i → InB z i bs → InB z i (clampAux m bs)
  | [], _, _, _, _ => by simp [clampAux, InB]
  | c :: cs, m, i, hm, h => by
    obtain ⟨⟨h1, h2⟩, h⟩ := h
    have hmax : ((max m c.1 : ℚ) : ℝ) ≤ z i := by push_cast; exact max_le hm h1
    simp only [clampAux, InB]
    exact ⟨⟨hmax, h2⟩, clampAux_InB hz cs _ (i + 1) (hmax.trans (hz (Nat.le_succ i))) h⟩

lemma lastLo_le {z : ℕ → ℝ} (hz : Monotone z) :
    ∀ (bs : List (ℚ × ℚ)) (m : ℚ) (i : ℕ), (m : ℝ) ≤ z i → InB z i bs →
      (lastLoAux m bs : ℝ) ≤ z (i + bs.length)
  | [], m, i, hm, _ => by simpa [lastLoAux] using hm
  | c :: cs, m, i, hm, h => by
    obtain ⟨⟨h1, _⟩, h⟩ := h
    have hmax : ((max m c.1 : ℚ) : ℝ) ≤ z i := by push_cast; exact max_le hm h1
    have := lastLo_le hz cs _ (i + 1) (hmax.trans (hz (Nat.le_succ i))) h
    simp only [lastLoAux, List.length_cons]
    rwa [show i + (cs.length + 1) = i + 1 + cs.length by omega]

lemma lastLo0_le {z : ℕ → ℝ} (hz : Monotone z) (hpos : ∀ i, 0 ≤ z i) {bs : List (ℚ × ℚ)}
    (hB : InB z 0 bs) : (lastLoAux 0 bs : ℝ) ≤ z bs.length := by
  simpa using lastLo_le hz bs 0 0 (by simpa using hpos 0) hB

lemma clamp_InB {z : ℕ → ℝ} (hz : Monotone z) (hpos : ∀ i, 0 ≤ z i) {bs : List (ℚ × ℚ)}
    (hB : InB z 0 bs) : InB z 0 (clamp bs) :=
  clampAux_InB hz bs 0 0 (by simpa using hpos 0) hB

lemma clamp_length (bs : List (ℚ × ℚ)) : (clamp bs).length = bs.length := clampAux_length 0 bs

/-! ## box-list lemmas -/

lemma InB_append {z : ℕ → ℝ} : ∀ (bs cs : List (ℚ × ℚ)) (i : ℕ),
    InB z i (bs ++ cs) ↔ InB z i bs ∧ InB z (i + bs.length) cs
  | [], cs, i => by simp [InB]
  | c :: bs, cs, i => by
    simp only [List.cons_append, InB, InB_append bs cs (i + 1), List.length_cons]
    rw [show i + 1 + bs.length = i + (bs.length + 1) by omega]
    tauto

lemma InB_replicate {z : ℕ → ℝ} (p q : ℚ) : ∀ (r i : ℕ),
    (∀ j, j < r → (p : ℝ) ≤ z (i + j) ∧ z (i + j) ≤ q) → InB z i (List.replicate r (p, q))
  | 0, _, _ => by simp [InB]
  | r + 1, i, h => by
    simp only [List.replicate_succ, InB]
    refine ⟨by simpa using h 0 (by omega), InB_replicate p q r (i + 1) (fun j hj => ?_)⟩
    have := h (j + 1) (by omega)
    rwa [show i + (j + 1) = i + 1 + j by omega] at this

lemma InB_get {z : ℕ → ℝ} : ∀ (bs : List (ℚ × ℚ)) (i k : ℕ) (x : ℚ × ℚ), InB z i bs → bs[k]? = some x →
    (x.1 : ℝ) ≤ z (i + k) ∧ z (i + k) ≤ x.2
  | [], _, _, _, _, h => by simp at h
  | c :: cs, i, 0, x, hB, h => by
    simp at h; subst h; simpa using hB.1
  | c :: cs, i, k + 1, x, hB, h => by
    simp at h
    have := InB_get cs (i + 1) k x hB.2 h
    rwa [show i + 1 + k = i + (k + 1) by omega] at this

lemma InB_set {z : ℕ → ℝ} : ∀ (bs : List (ℚ × ℚ)) (i k : ℕ) (x : ℚ × ℚ), InB z i bs →
    ((x.1 : ℝ) ≤ z (i + k) ∧ z (i + k) ≤ x.2) → InB z i (bs.set k x)
  | [], _, _, _, _, _ => by simp [InB]
  | c :: cs, i, 0, x, hB, hx => by
    simp only [List.set_cons_zero, InB]; exact ⟨by simpa using hx, hB.2⟩
  | c :: cs, i, k + 1, x, hB, hx => by
    simp only [List.set_cons_succ, InB]
    exact ⟨hB.1, InB_set cs (i + 1) k x hB.2 (by rwa [show i + 1 + k = i + (k + 1) by omega])⟩

lemma InB_mem {z : ℕ → ℝ} : ∀ (cs : List (ℚ × ℚ)) (i : ℕ) (c : ℚ × ℚ), InB z i cs → c ∈ cs →
    ∃ j, (c.1 : ℝ) ≤ z j ∧ z j ≤ c.2
  | [], _, _, _, h => by simp at h
  | d :: cs, i, c, hB, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨i, hB.1⟩
    · exact InB_mem cs (i + 1) c hB.2 h

/-! ## splits -/

def half (p q : ℚ) : ℚ := (p + q) / 2

def uSplit (bs : List (ℚ × ℚ)) : Base → Option (KSt × KSt)
  | .ub c => some (.node bs (.bd c (2 * cc0 bs c)), .node bs (.ub (2 * cc0 bs c)))
  | _ => none

def s0Split (bs : List (ℚ × ℚ)) : Base → Option (KSt × KSt)
  | .bd p q => some (.node bs (.bd p (half p q)), .node bs (.bd (half p q) q))
  | _ => none

def gSplit (bs : List (ℚ × ℚ)) : Base → Option (KSt × KSt)
  | .bd p q => if bs.length < 7 then
      some (.node (bs ++ List.replicate 1 (p, q)) (gbase bs.length 1 q), .gch bs p q 2) else none
  | _ => none

def bSplit (bs : List (ℚ × ℚ)) (b : Base) (k : ℕ) : Option (KSt × KSt) :=
  match bs[k]? with
  | some x => some (.node (bs.set k (x.1, half x.1 x.2)) b, .node (bs.set k (half x.1 x.2, x.2)) b)
  | none => none

def nodeSplit (bs : List (ℚ × ℚ)) (b : Base) : ℕ → Option (KSt × KSt)
  | 0 => uSplit bs b
  | 1 => s0Split bs b
  | 2 => gSplit bs b
  | k + 3 => bSplit bs b k

def gchSplit (bs : List (ℚ × ℚ)) (p q : ℚ) (r : ℕ) : Option (KSt × KSt) :=
  if bs.length + r ≤ 7 then
    some (.node (bs ++ List.replicate r (p, q)) (gbase bs.length r q), .gch bs p q (r + 1)) else none

def kSplit : KSt → ℕ → Option (KSt × KSt)
  | .node bs b, k => nodeSplit bs b k
  | .gch bs p q r, _ => gchSplit bs p q r

theorem uSplit_sound (bs : List (ℚ × ℚ)) (b : Base) (l r : KSt) (h : uSplit bs b = some (l, r))
    (hl : KSem l) (hr : KSem r) : NodeSem bs b := by
  cases b with
  | ub c =>
    simp only [uSplit, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    intro z hz hpos hB hb
    rcases le_total (z bs.length) ((2 * cc0 bs c : ℚ) : ℝ) with h1 | h1
    · exact hl z hz hpos hB ⟨hb, h1⟩
    · exact hr z hz hpos hB h1
  | bd _ _ => simp [uSplit] at h
  | no => simp [uSplit] at h

theorem s0Split_sound (bs : List (ℚ × ℚ)) (b : Base) (l r : KSt) (h : s0Split bs b = some (l, r))
    (hl : KSem l) (hr : KSem r) : NodeSem bs b := by
  cases b with
  | bd p q =>
    simp only [s0Split, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    intro z hz hpos hB hb
    rcases le_total (z bs.length) ((half p q : ℚ) : ℝ) with h1 | h1
    · exact hl z hz hpos hB ⟨hb.1, h1⟩
    · exact hr z hz hpos hB ⟨h1, hb.2⟩
  | ub _ => simp [s0Split] at h
  | no => simp [s0Split] at h

theorem gSplit_sound (bs : List (ℚ × ℚ)) (b : Base) (l r : KSt) (h : gSplit bs b = some (l, r))
    (hl : KSem l) (hr : KSem r) : NodeSem bs b := by
  cases b with
  | bd p q =>
    simp only [gSplit] at h
    by_cases h7 : bs.length < 7
    · rw [if_pos h7] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hall : ∀ s, 1 ≤ s → bs.length + s ≤ 7 →
          NodeSem (bs ++ List.replicate s (p, q)) (gbase bs.length s q) := by
        intro s hs1 hs2
        rcases Nat.eq_or_lt_of_le hs1 with rfl | hlt
        · exact hl
        · exact hr s hlt hs2
      intro z hz hpos hB hb
      obtain ⟨hpz, hzq⟩ := hb
      classical
      have hex : ∃ s, 1 ≤ s ∧ bs.length + s ≤ 7 ∧ (bs.length + s = 7 ∨ (q : ℝ) ≤ z (bs.length + s)) :=
        ⟨7 - bs.length, by omega, by omega, Or.inl (by omega)⟩
      obtain ⟨h1, h2, h3⟩ := Nat.find_spec hex
      have hmin : ∀ j, 1 ≤ j → j < Nat.find hex → z (bs.length + j) < q := by
        intro j hj1 hj2
        by_contra hc
        push_neg at hc
        exact Nat.find_min hex hj2 ⟨hj1, by omega, Or.inr hc⟩
      have hIn : InB z 0 (bs ++ List.replicate (Nat.find hex) (p, q)) := by
        rw [InB_append]
        refine ⟨hB, InB_replicate p q _ _ (fun j hj => ?_)⟩
        simp only [Nat.zero_add]
        rcases Nat.eq_zero_or_pos j with rfl | hj0
        · simp only [Nat.add_zero]; exact ⟨hpz, hzq⟩
        · exact ⟨hpz.trans (hz (Nat.le_add_right _ _)), (hmin j hj0 hj).le⟩
      have hBs : (gbase bs.length (Nat.find hex) q).ok
          (z (bs ++ List.replicate (Nat.find hex) (p, q)).length) := by
        simp only [List.length_append, List.length_replicate, gbase]
        split_ifs with he
        · trivial
        · exact h3.resolve_left he
      exact hall _ h1 h2 z hz hpos hIn hBs
    · rw [if_neg h7] at h; simp at h
  | ub _ => simp [gSplit] at h
  | no => simp [gSplit] at h

theorem bSplit_sound (bs : List (ℚ × ℚ)) (b : Base) (k : ℕ) (l r : KSt) (h : bSplit bs b k = some (l, r))
    (hl : KSem l) (hr : KSem r) : NodeSem bs b := by
  unfold bSplit at h
  cases hx : bs[k]? with
  | none => rw [hx] at h; simp at h
  | some x =>
    rw [hx] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    intro z hz hpos hB hb
    have hk := InB_get bs 0 k x hB hx
    simp only [Nat.zero_add] at hk
    rcases le_total (z k) ((half x.1 x.2 : ℚ) : ℝ) with h1 | h1
    · exact hl z hz hpos (InB_set bs 0 k _ hB (by simp only [Nat.zero_add]; exact ⟨hk.1, h1⟩))
        (by simpa using hb)
    · exact hr z hz hpos (InB_set bs 0 k _ hB (by simp only [Nat.zero_add]; exact ⟨h1, hk.2⟩))
        (by simpa using hb)

theorem gchSplit_sound (bs : List (ℚ × ℚ)) (p q : ℚ) (r : ℕ) (l l' : KSt)
    (h : gchSplit bs p q r = some (l, l')) (hl : KSem l) (hr : KSem l') : KSem (.gch bs p q r) := by
  unfold gchSplit at h
  by_cases h7 : bs.length + r ≤ 7
  · rw [if_pos h7] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    intro s hs1 hs2
    rcases Nat.eq_or_lt_of_le hs1 with rfl | hlt
    · exact hl
    · exact hr s hlt hs2
  · rw [if_neg h7] at h; simp at h

theorem kSplit_sound : ∀ (s : KSt) (k : ℕ) (a b : KSt), kSplit s k = some (a, b) → KSem a → KSem b → KSem s
  | .node bs b, k, l, r, h, hl, hr => by
    simp only [kSplit] at h
    show NodeSem bs b
    match k, h with
    | 0, h => exact uSplit_sound bs b l r h hl hr
    | 1, h => exact s0Split_sound bs b l r h hl hr
    | 2, h => exact gSplit_sound bs b l r h hl hr
    | k + 3, h => exact bSplit_sound bs b k l r h hl hr
  | .gch bs p q r, _, l, l', h, hl, hr => gchSplit_sound bs p q r l l' h hl hr

/-- the K = 6 hierarchy frame -/
def k6Frame : Frame where
  St := KSt
  deq := inferInstance
  Sem := KSem
  split := kSplit
  split_sound := kSplit_sound

end Delta5.K6
