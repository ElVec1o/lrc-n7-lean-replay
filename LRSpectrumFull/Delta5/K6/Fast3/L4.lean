import LRSpectrumFull.Delta5.K6.Fast3.Pool

/-!
# Delta5.K6.Fast3.L4: index-based M/N payload (no lists), LEAN_K6LEAF 2026-12-26

The payload of an M/N leaf is ONE natural number `T` of 32-bit lanes, read by index (`ln T i`, two kernel
operations, no list cells): lane 0 = `k` (number of windows), lanes `1 + 4j .. 4 + 4j` = window `j`
`(a, b, c, d)`, then `tj`, `tN`, `m` (length of the chain), then `m` pairs `(j, n)` from lane `4k + 4`.  The reader is untrusted:
`swLeafI_sound` holds for every `T`.  The check is the list-based `swCheckD`/`baseCheckN` on the lists
`winsFrom T 0 k` and `pairsFrom T (4k+4) 0 m` (equalities `winLoopI_eq`, `baseI_eq`, `chainI_eq`).
-/

open CoveringAtInfinity Delta5.Plan.All Delta5.K6 Delta5.K6.Fast Delta5.K6.Fast2

namespace Delta5.K6.Fast3

def ln (T i : ℕ) : ℕ := Nat.land (Nat.shiftRight T (Nat.mul 32 i)) 4294967295

def winsFrom (T : ℕ) : ℕ → ℕ → List (ℕ × ℕ × ℕ × ℕ)
  | _, 0 => []
  | i, f + 1 => (ln T (4 * i + 1), ln T (4 * i + 2), ln T (4 * i + 3), ln T (4 * i + 4)) :: winsFrom T (i + 1) f

def pairsFrom (T o : ℕ) : ℕ → ℕ → List (ℕ × ℕ)
  | _, 0 => []
  | i, m + 1 => (ln T (o + 2 * i), ln T (o + 2 * i + 1)) :: pairsFrom T o (i + 1) m

def winAt (T k j : ℕ) : Option (ℕ × ℕ × ℕ × ℕ) :=
  match Nat.ble k j with
  | true => none
  | false => some (ln T (4 * j + 1), ln T (4 * j + 2), ln T (4 * j + 3), ln T (4 * j + 4))

theorem winsFrom_get (T : ℕ) : ∀ (f i j : ℕ), (winsFrom T i f)[j]? =
    if j < f then some (ln T (4 * (i + j) + 1), ln T (4 * (i + j) + 2), ln T (4 * (i + j) + 3), ln T (4 * (i + j) + 4))
    else none
  | 0, i, j => by simp [winsFrom]
  | f + 1, i, 0 => by simp [winsFrom]
  | f + 1, i, j + 1 => by
    have ih := winsFrom_get T f (i + 1) j
    simp only [winsFrom, List.getElem?_cons_succ, ih]
    have e : i + 1 + j = i + (j + 1) := by omega
    rw [e]
    by_cases h : j < f
    · simp [h]
    · simp [h]

theorem winAt_eq (T k j : ℕ) : (winsFrom T 0 k)[j]? = winAt T k j := by
  rw [winsFrom_get]
  unfold winAt
  by_cases h : j < k
  · have : Nat.ble k j = false := by
      cases hb : Nat.ble k j
      · rfl
      · have := Nat.le_of_ble_eq_true hb; omega
    simp [h, this]
  · have : Nat.ble k j = true := Nat.ble_eq_true_of_le (by omega)
    simp [h, this]

def winLoopI (cl : List (ℕ × ℕ)) (T : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | f + 1, i => winD cl (ln T (4 * i + 1)) (ln T (4 * i + 2)) (ln T (4 * i + 3)) (ln T (4 * i + 4)) &&
      winLoopI cl T f (i + 1)

theorem winLoopI_eq (cl : List (ℕ × ℕ)) (T : ℕ) : ∀ (f i : ℕ),
    winLoopI cl T f i = (winsFrom T i f).all (fun w => winD cl w.1 w.2.1 w.2.2.1 w.2.2.2)
  | 0, i => by simp [winLoopI, winsFrom]
  | f + 1, i => by
    simp only [winLoopI, winsFrom, List.all_cons]
    rw [winLoopI_eq cl T f (i + 1)]

def chainI (T k kk hiN hiD o : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, rN, rD => decide (hiN * rD < rN * hiD)
  | m + 1, i, rN, rD =>
    match winAt T k (ln T (o + 2 * i)) with
    | none => false
    | some (a, b, c, d) =>
      decide (0 < a) && decide (0 < b) && decide (0 < c) && decide (0 < d) && decide (kk ≤ 8) &&
      (decide (kk = 0) || decide (a * d < c * b)) &&
      decide ((9 * ln T (o + 2 * i + 1) + 1 + kk) * d * rD ≤ rN * (9 * c)) &&
      (decide (kk = 0) || decide (kk * b * d * rD ≤ rN * (9 * (c * b - a * d)))) &&
      (decide (hiN * (9 * a) ≤ (9 * ln T (o + 2 * i + 1) + 8 - kk) * b * hiD) ||
        chainI T k kk hiN hiD o m (i + 1) ((9 * ln T (o + 2 * i + 1) + 8 - kk) * b) (9 * a))

theorem chainI_eq (T k kk hiN hiD o : ℕ) : ∀ (m i rN rD : ℕ),
    chainI T k kk hiN hiD o m i rN rD = chainN (winsFrom T 0 k) kk hiN hiD rN rD (pairsFrom T o i m)
  | 0, i, rN, rD => by simp [chainI, chainN, pairsFrom]
  | m + 1, i, rN, rD => by
    simp only [chainI, chainN, pairsFrom, winAt_eq]
    cases winAt T k (ln T (o + 2 * i)) with
    | none => rfl
    | some w =>
      obtain ⟨a, b, c, d⟩ := w
      dsimp only
      rw [chainI_eq T k kk hiN hiD o m (i + 1)]

def baseI (T k : ℕ) (bs : List (ℕ × ℕ)) (tj tN o m : ℕ) : NBase → Bool
  | .bd c0 c1 => chainI T k (fNeedK (6 - bs.length)) c1 SC o m 0 (cc0N bs c0) SC
  | .ub c0 => decide (bs.length = 6) && (match winAt T k tj with
      | some (a, b, c, d) => decide (0 < b) && decide (0 < c) && decide (0 < d) &&
          decide ((10 + 9 * tN) * a * d ≤ (8 + 9 * tN) * c * b) &&
          chainI T k 0 ((9 * tN + 1) * d) (9 * c) o m 0 (cc0N bs c0) SC
      | none => false)
  | .no => false

theorem baseI_eq (T k : ℕ) (bs : List (ℕ × ℕ)) (tj tN o m : ℕ) (b : NBase) :
    baseI T k bs tj tN o m b = baseCheckN bs (winsFrom T 0 k) (pairsFrom T o 0 m) tj tN b := by
  cases b with
  | no => rfl
  | bd c0 c1 => simp only [baseI, baseCheckN, chainI_eq]
  | ub c0 =>
    unfold baseI baseCheckN
    rw [← winAt_eq]
    rcases (winsFrom T 0 k)[tj]? with _ | ⟨a, b, c, d⟩
    · rfl
    · simp only [chainI_eq]

def swLeafI (bs : List (ℕ × ℕ)) (b : NBase) (T : ℕ) : Bool :=
  Nat.ble 4 bs.length && Nat.ble bs.length 6 &&
    winLoopI (clampN 0 bs) T (ln T 0) 0 &&
    baseI T (ln T 0) bs (ln T (4 * ln T 0 + 1)) (ln T (4 * ln T 0 + 2)) (4 * ln T 0 + 4) (ln T (4 * ln T 0 + 3)) b

theorem swLeafI_sound (bs : List (ℕ × ℕ)) (b : NBase) (T : ℕ) (h : swLeafI bs b T = true) :
    NodeSem (bs.map bq) (toBase b) := by
  unfold swLeafI at h
  rw [baseI_eq T (ln T 0) bs (ln T (4 * ln T 0 + 1)) (ln T (4 * ln T 0 + 2)) (4 * ln T 0 + 4)
    (ln T (4 * ln T 0 + 3)) b] at h
  simp only [Bool.and_eq_true, Nat.ble_eq, winLoopI_eq] at h
  obtain ⟨⟨⟨h4, h6⟩, hW⟩, hb⟩ := h
  refine swCheck_sound _ _ _ _ _ _ (swCheckN_imp bs b (winsFrom T 0 (ln T 0))
    (pairsFrom T (4 * ln T 0 + 4) 0 (ln T (4 * ln T 0 + 3))) (ln T (4 * ln T 0 + 1)) (ln T (4 * ln T 0 + 2))
    (swCheckD_imp _ _ _ _ _ _ ?_))
  simp only [swCheckD, Bool.and_eq_true, Nat.ble_eq]
  exact ⟨⟨⟨h4, h6⟩, hW⟩, hb⟩

def mI (P : ℕ) : NSt → ℕ → Bool
  | .node bs b, pl => Nat.beq bs.length 6 && swLeafI bs b (poolGet P pl)
  | _, _ => false

def nI (P : ℕ) : NSt → ℕ → Bool
  | .node bs b, pl => (Nat.beq bs.length 4 || Nat.beq bs.length 5) && swLeafI bs b (poolGet P pl)
  | _, _ => false

def mLeafI (P : ℕ) : Leaf nFrame where
  check := mI P
  sound := by
    intro s pl h
    cases s with
    | node bs b =>
      simp only [mI, Bool.and_eq_true] at h
      exact swLeafI_sound bs b _ h.2
    | gch _ _ _ _ => simp [mI] at h

def nLeafI (P : ℕ) : Leaf nFrame where
  check := nI P
  sound := by
    intro s pl h
    cases s with
    | node bs b =>
      simp only [nI, Bool.and_eq_true] at h
      exact swLeafI_sound bs b _ h.2
    | gch _ _ _ _ => simp [nI] at h

/-- leaf kinds, tags `2 … 9`: M, N, B, T, E, F integer leaves, then M, N index-lane leaves reading the pool -/
def leavesI (P : ℕ) : List (Leaf nFrame) := [mLeafN, nLeafN, bLeafN, tLeafN, eLeafN, fLeafN, mLeafI P, nLeafI P]

def chunkChkI (c : ChP) : Bool :=
  match walk nFrame (leavesI c.pool) (c.holes.map decSt) nextP (fuelOf c.toks) (decSt c.root) c.toks with
  | some r => r == 1
  | none => false

theorem chunkChkI_sound (c : ChP) (h : chunkChkI c = true) (hH : ∀ x ∈ c.holes, PSem x) : PSem c.root := by
  unfold chunkChkI at h
  split at h
  · rename_i r hr
    refine walk_sound nFrame (leavesI c.pool) (c.holes.map decSt) nextP ?_ _ _ _ _ hr
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    exact hH y hy
  · exact absurd h (by simp)

/-- **the chunk theorem for index-lane pooled chunks** -/
theorem chunkI_sound (c : ChP) (h : chunkChkI c = true) (hH : HSem c.holes) : PSem c.root :=
  chunkChkI_sound c h hH.all

end Delta5.K6.Fast3
