import LRSpectrumFull.Delta5.N7.P3.V64

/-!
# Delta5.N7.P3.MN64: the M and N leaves with 64-bit pool lanes (leaf tags 16 and 17), TILE_HEAVY 2026-12-27

`Fast3/L4.lean` reads the pooled M/N payload with 32-bit lanes (`ln`, tags 8 and 9); a leaf whose windows or chain
lanes reach 2^32 had to use the inline integer leaves (tags 2 and 3, `swLeafCheckN`, about a quarter of all M/N leaves
of the tile t00784).  This file is a renamed copy of the index reader of `L4.lean` with 64-bit lanes (`ln64`, `winsFrom64`
and `pairsFrom64` come from `V64.lean`): same statements, same proofs.  The reader and the pool stay untrusted:
`swLeafI_sound64` holds for every payload `T`.  `leaves8` = `leaves7` plus `mLeaf64` at index 14 (tag 16) and `nLeaf64`
at index 15 (tag 17); `chunkChk8` / `chunk8_sound` prove the same statement `PSem6 tbl root` as `chunk7_sound`.
-/

open CoveringAtInfinity Delta5.Plan.All Delta5.K6 Delta5.K6.Fast Delta5.K6.Fast2

namespace Delta5.K6.Fast3

def winAt64 (T k j : ℕ) : Option (ℕ × ℕ × ℕ × ℕ) :=
  match Nat.ble k j with
  | true => none
  | false => some (ln64 T (4 * j + 1), ln64 T (4 * j + 2), ln64 T (4 * j + 3), ln64 T (4 * j + 4))

theorem winsFrom_get64 (T : ℕ) : ∀ (f i j : ℕ), (winsFrom64 T i f)[j]? =
    if j < f then some (ln64 T (4 * (i + j) + 1), ln64 T (4 * (i + j) + 2), ln64 T (4 * (i + j) + 3), ln64 T (4 * (i + j) + 4))
    else none
  | 0, i, j => by simp [winsFrom64]
  | f + 1, i, 0 => by simp [winsFrom64]
  | f + 1, i, j + 1 => by
    have ih := winsFrom_get64 T f (i + 1) j
    simp only [winsFrom64, List.getElem?_cons_succ, ih]
    have e : i + 1 + j = i + (j + 1) := by omega
    rw [e]
    by_cases h : j < f
    · simp [h]
    · simp [h]

theorem winAt_eq64 (T k j : ℕ) : (winsFrom64 T 0 k)[j]? = winAt64 T k j := by
  rw [winsFrom_get64]
  unfold winAt64
  by_cases h : j < k
  · have : Nat.ble k j = false := by
      cases hb : Nat.ble k j
      · rfl
      · have := Nat.le_of_ble_eq_true hb; omega
    simp [h, this]
  · have : Nat.ble k j = true := Nat.ble_eq_true_of_le (by omega)
    simp [h, this]

def winLoopI64 (cl : List (ℕ × ℕ)) (T : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | f + 1, i => winD cl (ln64 T (4 * i + 1)) (ln64 T (4 * i + 2)) (ln64 T (4 * i + 3)) (ln64 T (4 * i + 4)) &&
      winLoopI64 cl T f (i + 1)

theorem winLoopI_eq64 (cl : List (ℕ × ℕ)) (T : ℕ) : ∀ (f i : ℕ),
    winLoopI64 cl T f i = (winsFrom64 T i f).all (fun w => winD cl w.1 w.2.1 w.2.2.1 w.2.2.2)
  | 0, i => by simp [winLoopI64, winsFrom64]
  | f + 1, i => by
    simp only [winLoopI64, winsFrom64, List.all_cons]
    rw [winLoopI_eq64 cl T f (i + 1)]

def chainI64 (T k kk hiN hiD o : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, rN, rD => decide (hiN * rD < rN * hiD)
  | m + 1, i, rN, rD =>
    match winAt64 T k (ln64 T (o + 2 * i)) with
    | none => false
    | some (a, b, c, d) =>
      decide (0 < a) && decide (0 < b) && decide (0 < c) && decide (0 < d) && decide (kk ≤ 8) &&
      (decide (kk = 0) || decide (a * d < c * b)) &&
      decide ((9 * ln64 T (o + 2 * i + 1) + 1 + kk) * d * rD ≤ rN * (9 * c)) &&
      (decide (kk = 0) || decide (kk * b * d * rD ≤ rN * (9 * (c * b - a * d)))) &&
      (decide (hiN * (9 * a) ≤ (9 * ln64 T (o + 2 * i + 1) + 8 - kk) * b * hiD) ||
        chainI64 T k kk hiN hiD o m (i + 1) ((9 * ln64 T (o + 2 * i + 1) + 8 - kk) * b) (9 * a))

theorem chainI_eq64 (T k kk hiN hiD o : ℕ) : ∀ (m i rN rD : ℕ),
    chainI64 T k kk hiN hiD o m i rN rD = chainN (winsFrom64 T 0 k) kk hiN hiD rN rD (pairsFrom64 T o i m)
  | 0, i, rN, rD => by simp [chainI64, chainN, pairsFrom64]
  | m + 1, i, rN, rD => by
    simp only [chainI64, chainN, pairsFrom64, winAt_eq64]
    cases winAt64 T k (ln64 T (o + 2 * i)) with
    | none => rfl
    | some w =>
      obtain ⟨a, b, c, d⟩ := w
      dsimp only
      rw [chainI_eq64 T k kk hiN hiD o m (i + 1)]

def baseI64 (T k : ℕ) (bs : List (ℕ × ℕ)) (tj tN o m : ℕ) : NBase → Bool
  | .bd c0 c1 => chainI64 T k (fNeedK (6 - bs.length)) c1 SC o m 0 (cc0N bs c0) SC
  | .ub c0 => decide (bs.length = 6) && (match winAt64 T k tj with
      | some (a, b, c, d) => decide (0 < b) && decide (0 < c) && decide (0 < d) &&
          decide ((10 + 9 * tN) * a * d ≤ (8 + 9 * tN) * c * b) &&
          chainI64 T k 0 ((9 * tN + 1) * d) (9 * c) o m 0 (cc0N bs c0) SC
      | none => false)
  | .no => false

theorem baseI_eq64 (T k : ℕ) (bs : List (ℕ × ℕ)) (tj tN o m : ℕ) (b : NBase) :
    baseI64 T k bs tj tN o m b = baseCheckN bs (winsFrom64 T 0 k) (pairsFrom64 T o 0 m) tj tN b := by
  cases b with
  | no => rfl
  | bd c0 c1 => simp only [baseI64, baseCheckN, chainI_eq64]
  | ub c0 =>
    unfold baseI64 baseCheckN
    rw [← winAt_eq64]
    rcases (winsFrom64 T 0 k)[tj]? with _ | ⟨a, b, c, d⟩
    · rfl
    · simp only [chainI_eq64]

def swLeafI64 (bs : List (ℕ × ℕ)) (b : NBase) (T : ℕ) : Bool :=
  Nat.ble 4 bs.length && Nat.ble bs.length 6 &&
    winLoopI64 (clampN 0 bs) T (ln64 T 0) 0 &&
    baseI64 T (ln64 T 0) bs (ln64 T (4 * ln64 T 0 + 1)) (ln64 T (4 * ln64 T 0 + 2)) (4 * ln64 T 0 + 4) (ln64 T (4 * ln64 T 0 + 3)) b

theorem swLeafI_sound64 (bs : List (ℕ × ℕ)) (b : NBase) (T : ℕ) (h : swLeafI64 bs b T = true) :
    NodeSem (bs.map bq) (toBase b) := by
  unfold swLeafI64 at h
  rw [baseI_eq64 T (ln64 T 0) bs (ln64 T (4 * ln64 T 0 + 1)) (ln64 T (4 * ln64 T 0 + 2)) (4 * ln64 T 0 + 4)
    (ln64 T (4 * ln64 T 0 + 3)) b] at h
  simp only [Bool.and_eq_true, Nat.ble_eq, winLoopI_eq64] at h
  obtain ⟨⟨⟨h4, h6⟩, hW⟩, hb⟩ := h
  refine swCheck_sound _ _ _ _ _ _ (swCheckN_imp bs b (winsFrom64 T 0 (ln64 T 0))
    (pairsFrom64 T (4 * ln64 T 0 + 4) 0 (ln64 T (4 * ln64 T 0 + 3))) (ln64 T (4 * ln64 T 0 + 1)) (ln64 T (4 * ln64 T 0 + 2))
    (swCheckD_imp _ _ _ _ _ _ ?_))
  simp only [swCheckD, Bool.and_eq_true, Nat.ble_eq]
  exact ⟨⟨⟨h4, h6⟩, hW⟩, hb⟩

def mI64 (P : ℕ) : NSt → ℕ → Bool
  | .node bs b, pl => Nat.beq bs.length 6 && swLeafI64 bs b (poolGet P pl)
  | _, _ => false

def nI64 (P : ℕ) : NSt → ℕ → Bool
  | .node bs b, pl => (Nat.beq bs.length 4 || Nat.beq bs.length 5) && swLeafI64 bs b (poolGet P pl)
  | _, _ => false

def mLeafI64 (P : ℕ) : Leaf nFrame where
  check := mI64 P
  sound := by
    intro s pl h
    cases s with
    | node bs b =>
      simp only [mI64, Bool.and_eq_true] at h
      exact swLeafI_sound64 bs b _ h.2
    | gch _ _ _ _ => simp [mI64] at h

def nLeafI64 (P : ℕ) : Leaf nFrame where
  check := nI64 P
  sound := by
    intro s pl h
    cases s with
    | node bs b =>
      simp only [nI64, Bool.and_eq_true] at h
      exact swLeafI_sound64 bs b _ h.2
    | gch _ _ _ _ => simp [nI64] at h


/-- tags 2 .. 15 as in `leaves7`, 16 = M with 64-bit lanes, 17 = N with 64-bit lanes -/
def leaves8 (tbl : List (List Ent)) (P : ℕ) : List (Leaf (nFrameH tbl)) :=
  leaves7 tbl P ++ [convH tbl (conv (mLeafI64 P)), convH tbl (conv (nLeafI64 P))]

def chunkChk8 (tbl : List (List Ent)) (c : ChP) : Bool :=
  match walk (nFrameH tbl) (leaves8 tbl c.pool) (c.holes.map decSt) nextP (fuelOf c.toks) (decSt c.root) c.toks with
  | some r => r == 1
  | none => false

theorem chunkChk8_sound (tbl : List (List Ent)) (c : ChP) (h : chunkChk8 tbl c = true)
    (hH : ∀ x ∈ c.holes, PSem6 tbl x) : PSem6 tbl c.root := by
  unfold chunkChk8 at h
  split at h
  · rename_i r hr
    refine walk_sound (nFrameH tbl) (leaves8 tbl c.pool) (c.holes.map decSt) nextP ?_ _ _ _ _ hr
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    exact hH y hy
  · exact absurd h (by simp)

/-- **the chunk theorem with P, Q, 64-bit V, M and N**: same statement as `chunk7_sound` -/
theorem chunk8_sound (tbl : List (List Ent)) (c : ChP) (h : chunkChk8 tbl c = true) (hH : HSem6 tbl c.holes) :
    PSem6 tbl c.root :=
  chunkChk8_sound tbl c h hH.all

end Delta5.K6.Fast3

#print axioms Delta5.K6.Fast3.swLeafI_sound64
#print axioms Delta5.K6.Fast3.chunk8_sound
