import LRSpectrumFull.Delta5.K6.Fast2.Pack

/-!
# Delta5.K6.Fast3.L3: cheaper M and N leaves (LEAN_K6LEAF, 2026-12-26)

New leaf kinds `mLeaf3` (tag 8) and `nLeaf3` (tag 9) for `Delta5.K6.Fast2.Pack`-style chunks.  Both check exactly
what the integer leaves `mCheckN`, `nCheckN` of `Fast.NC` check (soundness: `swCheckD_imp` reduces to `swCheckN_imp`),
but

* the payload is a stream of fixed 40-bit LANES (`decL`, sentinel 1 on top) instead of the 7-bit-header bit lists of
  `decList`: two kernel-accelerated Nat operations per number instead of about ten;
* the boxes are clamped once per leaf (`clampN 0 bs`) and every window is tested with `Nat.ble` and the products
  of the window (9a, b*SC, 9bSC, 9c, d*SC) formed once per window (`winD`, `boxD`).

The decoder is untrusted: soundness holds for every payload (`swLeafD_sound`).
-/

open CoveringAtInfinity Delta5.Plan.All Delta5.K6 Delta5.K6.Fast Delta5.K6.Fast2

namespace Delta5.K6.Fast3

/-- lanes of 40 bits, sentinel `1` on top -/
def decL : ℕ → ℕ → List ℕ
  | 0, _ => []
  | f + 1, x =>
    match Nat.ble x 1 with
    | true => []
    | false => Nat.land x 1099511627775 :: decL f (Nat.shiftRight x 40)

/-- one box test; raw `Nat` operations (no instance unfolding in the kernel) -/
def boxD (a9 bS bS9 c9 dS x y : ℕ) : Bool :=
  Nat.ble bS (Nat.mul a9 x) &&
    Nat.ble (Nat.mul c9 y) (Nat.mul (Nat.add (Nat.mul 9 (Nat.div (Nat.sub (Nat.mul a9 x) bS) bS9)) 8) dS)

theorem boxD_eq (a9 bS bS9 c9 dS x y : ℕ) : boxD a9 bS bS9 c9 dS x y =
    (Nat.ble bS (a9 * x) && Nat.ble (c9 * y) ((9 * ((a9 * x - bS) / bS9) + 8) * dS)) := rfl

theorem boxD_imp {a b c d x y : ℕ}
    (h : boxD (9 * a) (b * SC) (9 * (b * SC)) (9 * c) (d * SC) x y = true) : boxOKN a b c d x y = true := by
  have e : 9 * b * SC = 9 * (b * SC) := Nat.mul_assoc 9 b SC
  rw [boxD_eq] at h
  simp only [boxOKN, Bool.and_eq_true, Nat.ble_eq, decide_eq_true_eq, e, Nat.mul_assoc] at h ⊢
  exact h

def winD (cl : List (ℕ × ℕ)) (a b c d : ℕ) : Bool :=
  Nat.ble 1 b && Nat.ble 1 d && Nat.ble b (9 * a) && Nat.ble (a * d) (c * b) &&
    (Nat.ble (9 * c) (8 * d) || (Nat.ble (10 * b) (9 * a) && Nat.ble (9 * c) (17 * d))) &&
    cl.all (fun e => boxD (9 * a) (b * SC) (9 * (b * SC)) (9 * c) (d * SC) e.1 e.2)

theorem winD_imp {bs : List (ℕ × ℕ)} {a b c d : ℕ} (h : winD (clampN 0 bs) a b c d = true) :
    winOKN bs a b c d = true := by
  simp only [winD, Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  simp only [winOKN, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true]
  exact ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, fun e he => boxD_imp (h6 e he)⟩

def swCheckD (bs : List (ℕ × ℕ)) (b : NBase) (W : List (ℕ × ℕ × ℕ × ℕ)) (ch : List (ℕ × ℕ)) (tj tN : ℕ) : Bool :=
  Nat.ble 4 bs.length && Nat.ble bs.length 6 &&
    (let cl := clampN 0 bs; W.all (fun w => winD cl w.1 w.2.1 w.2.2.1 w.2.2.2)) && baseCheckN bs W ch tj tN b

theorem swCheckD_imp (bs : List (ℕ × ℕ)) (b : NBase) (W : List (ℕ × ℕ × ℕ × ℕ)) (ch : List (ℕ × ℕ)) (tj tN : ℕ)
    (h : swCheckD bs b W ch tj tN = true) : swCheckN bs b W ch tj tN = true := by
  simp only [swCheckD, Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨⟨⟨h4, h6⟩, hW⟩, hb⟩ := h
  simp only [swCheckN, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨⟨h4, h6⟩, ?_⟩, hb⟩
  rw [List.all_eq_true] at hW ⊢
  intro w hw
  exact winD_imp (hW w hw)

def swLeafD (bs : List (ℕ × ℕ)) (b : NBase) : List ℕ → Bool
  | k :: rest =>
    match parseWinsN k rest with
    | some (W, tj :: tN :: r) => swCheckD bs b W (parsePairs r) tj tN
    | _ => false
  | [] => false

theorem swLeafD_sound (bs : List (ℕ × ℕ)) (b : NBase) (l : List ℕ) (h : swLeafD bs b l = true) :
    NodeSem (bs.map bq) (toBase b) := by
  unfold swLeafD at h
  rcases l with _ | ⟨k, rest⟩
  · simp at h
  · simp only at h
    cases hp : parseWinsN k rest with
    | none => rw [hp] at h; simp at h
    | some p =>
      obtain ⟨W, r⟩ := p
      rw [hp] at h
      rcases r with _ | ⟨tj, _ | ⟨tN, r'⟩⟩
      · simp at h
      · simp at h
      · simp only at h
        exact swCheck_sound _ _ _ _ _ _ (swCheckN_imp bs b W (parsePairs r') tj tN (swCheckD_imp _ _ _ _ _ _ h))

def m3Check : NSt → ℕ → Bool
  | .node bs b, pl => Nat.beq bs.length 6 && swLeafD bs b (decL 4096 pl)
  | _, _ => false

def n3Check : NSt → ℕ → Bool
  | .node bs b, pl => (Nat.beq bs.length 4 || Nat.beq bs.length 5) && swLeafD bs b (decL 4096 pl)
  | _, _ => false

def mLeaf3 : Leaf nFrame where
  check := m3Check
  sound := by
    intro s pl h
    cases s with
    | node bs b =>
      simp only [m3Check, Bool.and_eq_true] at h
      exact swLeafD_sound bs b _ h.2
    | gch _ _ _ _ => simp [m3Check] at h

def nLeaf3 : Leaf nFrame where
  check := n3Check
  sound := by
    intro s pl h
    cases s with
    | node bs b =>
      simp only [n3Check, Bool.and_eq_true] at h
      exact swLeafD_sound bs b _ h.2
    | gch _ _ _ _ => simp [n3Check] at h

/-- leaf kinds, tags `2 … 9`: M, N, B, T, E, F (integer, `Fast.NC`), then M3, N3 (lane payloads) -/
def n3Leaves : List (Leaf nFrame) := [mLeafN, nLeafN, bLeafN, tLeafN, eLeafN, fLeafN, mLeaf3, nLeaf3]

def chunkChk3 (c : Ch) : Bool :=
  match walk nFrame n3Leaves (c.holes.map decSt) nextP (fuelOf c.toks) (decSt c.root) c.toks with
  | some r => r == 1
  | none => false

theorem chunkChk3_sound (c : Ch) (h : chunkChk3 c = true) (hH : ∀ x ∈ c.holes, PSem x) : PSem c.root := by
  unfold chunkChk3 at h
  split at h
  · rename_i r hr
    refine walk_sound nFrame n3Leaves (c.holes.map decSt) nextP ?_ _ _ _ _ hr
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    exact hH y hy
  · exact absurd h (by simp)

/-- **the chunk theorem for lane leaves** -/
theorem chunk3_sound (c : Ch) (h : chunkChk3 c = true) (hH : HSem c.holes) : PSem c.root :=
  chunkChk3_sound c h hH.all

end Delta5.K6.Fast3
