import LRSpectrumFull.Delta5.Plan.All.Frame
import LRSpectrumFull.Delta5.New.A.Leaves

/-!
# New.A.LeafFrame: MW (kind 10) and CORNER (kind 11) as plug-in leaf kinds of `Plan/All/Frame.lean`

* `u6Frame L`   : a `Frame` whose states are boxes `Fin 5 → ℤ × ℤ` (`(lo i, hi i)`, units `2^-30`), meaning
                  `BoxSem L lo hi` (U(6;L) on the box, sorted cone), split payload `p` = coordinate `p % 5`,
                  cut at `(p / 5) / 2^30` (any cut is sound).
* `mwLeaf L T`  : payload `p` indexes the table `T` of MW data `(M, s, sh, ga, gb)`; check = `mwCheck`.
* `cornerLeaf L`: payload `p` is the lap `M` (as a natural number); check = `cornerCheck`.
* `u6_chk_sound`: the generic walker with these two kinds is sound for every decoder.
* Controls (kernel `decide`): one accepted MW leaf, one accepted CORNER leaf (the margin case
  `x = 19`, `E = 1/4`), and three rejected ones (gap below 2/9; `36 E = x`; lap not in `L`).
-/

namespace Delta5.New.A

open Delta5.Plan.All

/-- box state: `(lo i, hi i)` in units `2^-30` -/
abbrev BoxSt := Fin 5 → ℤ × ℤ

def boxLo (b : BoxSt) : Fin 5 → ℤ := fun i => (b i).1
def boxHi (b : BoxSt) : Fin 5 → ℤ := fun i => (b i).2

/-- split payload `p`: coordinate `p % 5`, cut `p / 5` (units `2^-30`). -/
def boxSplit (b : BoxSt) (p : ℕ) : Option (BoxSt × BoxSt) :=
  some (Function.update b ⟨p % 5, Nat.mod_lt _ (by norm_num)⟩ ((b ⟨p % 5, Nat.mod_lt _ (by norm_num)⟩).1, ((p / 5 : ℕ) : ℤ)),
        Function.update b ⟨p % 5, Nat.mod_lt _ (by norm_num)⟩ (((p / 5 : ℕ) : ℤ), (b ⟨p % 5, Nat.mod_lt _ (by norm_num)⟩).2))

theorem boxSplit_sound (L : List ℤ) (b : BoxSt) (p : ℕ) (l r : BoxSt) (h : boxSplit b p = some (l, r))
    (hl : BoxSem L (boxLo l) (boxHi l)) (hr : BoxSem L (boxLo r) (boxHi r)) : BoxSem L (boxLo b) (boxHi b) := by
  simp only [boxSplit, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  intro v hv hbox
  set i : Fin 5 := ⟨p % 5, Nat.mod_lt _ (by norm_num)⟩ with hi
  set c : ℤ := ((p / 5 : ℕ) : ℤ) with hc
  rcases le_total (v i) ((c : ℝ) / 2 ^ 30) with h1 | h1
  · refine hl v hv (fun j => ?_)
    by_cases hj : j = i
    · subst hj; simp only [boxLo, boxHi, Function.update_self]; exact ⟨(hbox _).1, h1⟩
    · simp only [boxLo, boxHi, Function.update_of_ne hj]; exact hbox j
  · refine hr v hv (fun j => ?_)
    by_cases hj : j = i
    · subst hj; simp only [boxLo, boxHi, Function.update_self]; exact ⟨h1, (hbox _).2⟩
    · simp only [boxLo, boxHi, Function.update_of_ne hj]; exact hbox j

/-- the U(6;L) box frame -/
def u6Frame (L : List ℤ) : Frame where
  St := BoxSt
  deq := inferInstance
  Sem := fun b => BoxSem L (boxLo b) (boxHi b)
  split := boxSplit
  split_sound := fun s p a b h ha hb => boxSplit_sound L s p a b h ha hb

/-- kind 10: MW leaf, data from the table `T` -/
def mwLeaf (L : List ℤ) (T : List (ℤ × ℤ × ℤ × ℤ × ℤ)) : Leaf (u6Frame L) where
  check := fun b p =>
    match T[p]? with
    | some (M, s, sh, ga, gb) => mwCheck L (boxLo b) (boxHi b) M s sh ga gb
    | none => false
  sound := by
    intro b p h
    split at h
    · exact mwCheck_sound L _ _ _ _ _ _ _ h
    · exact absurd h (by simp)

/-- kind 11: CORNER leaf, payload = lap `M` -/
def cornerLeaf (L : List ℤ) : Leaf (u6Frame L) where
  check := fun b p => cornerCheck L (boxLo b) (boxHi b) (p : ℤ)
  sound := fun b p h => cornerCheck_sound L _ _ _ h

/-- the generic walker of `Plan/All/Frame` with leaf kinds `[MW, CORNER]` (tags 2 and 3) is sound. -/
theorem u6_chk_sound (L : List ℤ) (T : List (ℤ × ℤ × ℤ × ℤ × ℤ)) (H : List BoxSt)
    (next : ℕ → Option (ℕ × ℕ × ℕ)) (fuel : ℕ) (root : BoxSt) (c : ℕ)
    (h : chk (u6Frame L) [mwLeaf L T, cornerLeaf L] H next fuel root c = true)
    (hH : ∀ x ∈ H, BoxSem L (boxLo x) (boxHi x)) : BoxSem L (boxLo root) (boxHi root) :=
  chk_sound (u6Frame L) _ H next fuel root c h hH

/-! ## controls (kernel `decide`) -/

/-- accepted MW leaf: five equal speeds 64, lap 0, `s = 1/8`, `sh = s + 1/64`, gap `(1/4, 1/2)`. -/
example : mwCheck [0] (fun _ => 2 ^ 36) (fun _ => 2 ^ 36) 0 (2 ^ 41) (9 * 2 ^ 38) (2 ^ 72) (2 ^ 73) = true := by
  decide

/-- rejected MW leaf: same, gap shrunk below `2/9`. -/
example : mwCheck [0] (fun _ => 2 ^ 36) (fun _ => 2 ^ 36) 0 (2 ^ 41) (9 * 2 ^ 38) (2 ^ 72) (2 ^ 72 + 2 ^ 71 + 2 ^ 70) = false := by
  decide

/-- accepted CORNER leaf: `x = 19`, `E = 1/4`. -/
example : cornerCheck [4] (fun i => if i = 4 then 19 * 2 ^ 30 + 2 ^ 28 else 19 * 2 ^ 30)
    (fun i => if i = 4 then 19 * 2 ^ 30 + 2 ^ 28 else 19 * 2 ^ 30) 4 = true := by
  decide

/-- rejected CORNER leaf: `x = 9`, `E = 1/4`, so `36 E = x`. -/
example : cornerCheck [4] (fun i => if i = 4 then 9 * 2 ^ 30 + 2 ^ 28 else 9 * 2 ^ 30)
    (fun i => if i = 4 then 9 * 2 ^ 30 + 2 ^ 28 else 9 * 2 ^ 30) 4 = false := by
  decide

/-- rejected CORNER leaf: lap not in the list. -/
example : cornerCheck [3] (fun i => if i = 4 then 19 * 2 ^ 30 + 2 ^ 28 else 19 * 2 ^ 30)
    (fun i => if i = 4 then 19 * 2 ^ 30 + 2 ^ 28 else 19 * 2 ^ 30) 4 = false := by
  decide

end Delta5.New.A
