import LRSpectrumFull.Delta5.N7.P3.Land
import LRSpectrumFull.Delta5.N7.P3.Ulow
import LRSpectrumFull.Delta5.N7.P3.TileNode

/-!
# N7.P3.Tree: the closed-cover test of the P3 plan, `planOK`, and `plan_union` (LEAN_P3, 2026-12-27; WRITTEN, NOT COMPILED)

The plan is a guillotine partition of the strip `[1, 11/2] × [16, 320]` in `(z_1, z_2)` into LAND, ULOW and TILE boxes
(`gen/gen_p3.py` rebuilds the cut tree from the plan file and checks it exactly).  The Rust ledger proves the cover by disjointness
plus area equality on half-open boxes; the Lean test is NOT area arithmetic: it is a recursive CLOSED-cover test.

* `Tree`: a leaf is a LAND / ULOW / TILE box; `sx s l r` and `sy s l r` cut the current rectangle at `z_1 = s` / `z_2 = s`.
* `Tree.chk x0 x1 y0 y1 t`: every cut value lies in the current rectangle, and at a leaf the rectangle is INSIDE the (closed) box
  and the box's own test passes (`landB`, `ulowB`, `tileShape`).
* `Tree.chk_sound`: if `chk` holds, every sorted `w ≥ 1` in the closed rectangle is covered, GIVEN `St 6` of the lists
  (`P3Lists`) and `TileCov` of the TILE boxes in the tree.
* `Skel`/`Chunk`: the plan is cut into chunks (small modules); the skeleton refers to chunk `k`, whose rectangle must contain the
  current one.  `planOK sk cs` = skeleton test and all chunk tests; `plan_union` is the soundness.
-/

open CoveringAtInfinity

namespace Delta5.P3
open Delta5.Written

inductive Tree
  | land (c : LandCell)
  | ulow (c : UlowCell)
  | tile (b : Box3)
  | sx (s : ℚ) (l r : Tree)
  | sy (s : ℚ) (l r : Tree)

/-- a TILE leaf has `z_3`-base equal to its `z_2` lower end (so `w 1 ≤ w 2` gives `a3 ≤ w 2`) -/
def tileShape (b : Box3) : Bool := decide (b.a3 = b.a2)

def Tree.chk : Tree → ℚ → ℚ → ℚ → ℚ → Bool
  | .land c, x0, x1, y0, y1 =>
      landB c && decide (c.a0 ≤ x0 ∧ x1 ≤ c.a1 ∧ c.c0 ≤ y0 ∧ y1 ≤ c.c1)
  | .ulow c, x0, x1, y0, _ =>
      ulowB c && decide (c.a0 ≤ x0 ∧ x1 ≤ c.a1 ∧ c.C ≤ y0)
  | .tile b, x0, x1, y0, y1 =>
      tileShape b && decide (b.a1 ≤ x0 ∧ x1 ≤ b.b1 ∧ b.a2 ≤ y0 ∧ y1 ≤ b.b2)
  | .sx s l r, x0, x1, y0, y1 =>
      decide (x0 ≤ s ∧ s ≤ x1) && l.chk x0 s y0 y1 && r.chk s x1 y0 y1
  | .sy s l r, x0, x1, y0, y1 =>
      decide (y0 ≤ s ∧ s ≤ y1) && l.chk x0 x1 y0 s && r.chk x0 x1 s y1

/-- the TILE boxes of a tree -/
def Tree.tiles : Tree → List Box3
  | .tile b => [b]
  | .sx _ l r => l.tiles ++ r.tiles
  | .sy _ l r => l.tiles ++ r.tiles
  | _ => []

/-- soundness of the tree test -/
theorem Tree.chk_sound (Lt : P3Lists) : ∀ (t : Tree) (x0 x1 y0 y1 : ℚ), t.chk x0 x1 y0 y1 = true →
    (∀ b ∈ t.tiles, TileCov b) → ∀ w : Fin 7 → ℝ, Monotone w → (∀ i, 1 ≤ w i) →
    (x0 : ℝ) ≤ w 0 → w 0 ≤ (x1 : ℝ) → (y0 : ℝ) ≤ w 1 → w 1 ≤ (y1 : ℝ) → Covered 2 (delta 7) w := by
  intro t
  induction t with
  | land c =>
    intro x0 x1 y0 y1 h _ w hm hw g0 g1 g2 g3
    simp only [Tree.chk, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hb, q0, q1, q2, q3⟩ := h
    have r0 : (c.a0 : ℝ) ≤ (x0 : ℝ) := (Rat.cast_le (K := ℝ)).2 q0
    have r1 : (x1 : ℝ) ≤ (c.a1 : ℝ) := (Rat.cast_le (K := ℝ)).2 q1
    have r2 : (c.c0 : ℝ) ≤ (y0 : ℝ) := (Rat.cast_le (K := ℝ)).2 q2
    have r3 : (y1 : ℝ) ≤ (c.c1 : ℝ) := (Rat.cast_le (K := ℝ)).2 q3
    exact land_cell_covered c hb (st_listOf Lt c.list) w hm hw (by linarith) (by linarith) (by linarith)
      (by linarith)
  | ulow c =>
    intro x0 x1 y0 y1 h _ w hm hw g0 g1 g2 g3
    simp only [Tree.chk, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hb, q0, q1, q2⟩ := h
    have r0 : (c.a0 : ℝ) ≤ (x0 : ℝ) := (Rat.cast_le (K := ℝ)).2 q0
    have r1 : (x1 : ℝ) ≤ (c.a1 : ℝ) := (Rat.cast_le (K := ℝ)).2 q1
    have r2 : (c.C : ℝ) ≤ (y0 : ℝ) := (Rat.cast_le (K := ℝ)).2 q2
    exact ulow_cell_covered c hb (st_listOf Lt c.list) w hm hw (by linarith) (by linarith) (by linarith)
  | tile b =>
    intro x0 x1 y0 y1 h ht w hm hw g0 g1 g2 g3
    simp only [Tree.chk, tileShape, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨e3, q0, q1, q2, q3⟩ := h
    have r0 : (b.a1 : ℝ) ≤ (x0 : ℝ) := (Rat.cast_le (K := ℝ)).2 q0
    have r1 : (x1 : ℝ) ≤ (b.b1 : ℝ) := (Rat.cast_le (K := ℝ)).2 q1
    have r2 : (b.a2 : ℝ) ≤ (y0 : ℝ) := (Rat.cast_le (K := ℝ)).2 q2
    have r3 : (y1 : ℝ) ≤ (b.b2 : ℝ) := (Rat.cast_le (K := ℝ)).2 q3
    have e3r : (b.a3 : ℝ) = (b.a2 : ℝ) := by rw [e3]
    have hb : TileCov b := ht b (by simp [Tree.tiles])
    have h12 : w 1 ≤ w 2 := hm (by decide)
    exact hb w hm hw (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  | sx s l r ihl ihr =>
    intro x0 x1 y0 y1 h ht w hm hw g0 g1 g2 g3
    simp only [Tree.chk, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨hs0, hs1⟩, hl⟩, hr⟩ := h
    have htl : ∀ b ∈ l.tiles, TileCov b := fun b hb => ht b (by simp [Tree.tiles, hb])
    have htr : ∀ b ∈ r.tiles, TileCov b := fun b hb => ht b (by simp [Tree.tiles, hb])
    rcases le_total (w 0) (s : ℝ) with hle | hge
    · exact ihl x0 s y0 y1 hl htl w hm hw g0 hle g2 g3
    · exact ihr s x1 y0 y1 hr htr w hm hw hge g1 g2 g3
  | sy s l r ihl ihr =>
    intro x0 x1 y0 y1 h ht w hm hw g0 g1 g2 g3
    simp only [Tree.chk, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨hs0, hs1⟩, hl⟩, hr⟩ := h
    have htl : ∀ b ∈ l.tiles, TileCov b := fun b hb => ht b (by simp [Tree.tiles, hb])
    have htr : ∀ b ∈ r.tiles, TileCov b := fun b hb => ht b (by simp [Tree.tiles, hb])
    rcases le_total (w 1) (s : ℝ) with hle | hge
    · exact ihl x0 x1 y0 s hl htl w hm hw g0 g1 g2 hle
    · exact ihr x0 x1 s y1 hr htr w hm hw g0 g1 hge g3

/-! ## chunks and the skeleton -/

/-- a closed rectangle `[x0, x1] × [y0, y1]` in `(z_1, z_2)` -/
structure Rc where
  x0 : ℚ
  x1 : ℚ
  y0 : ℚ
  y1 : ℚ

abbrev Chunk := Rc × Tree

def ChunkOK (c : Chunk) : Bool := c.2.chk c.1.x0 c.1.x1 c.1.y0 c.1.y1

inductive Skel
  | ref (k : ℕ)
  | sx (s : ℚ) (l r : Skel)
  | sy (s : ℚ) (l r : Skel)

def Skel.chk (cs : List Chunk) : Skel → ℚ → ℚ → ℚ → ℚ → Bool
  | .ref k, x0, x1, y0, y1 =>
      match cs[k]? with
      | some c => decide (c.1.x0 ≤ x0 ∧ x1 ≤ c.1.x1 ∧ c.1.y0 ≤ y0 ∧ y1 ≤ c.1.y1)
      | none => false
  | .sx s l r, x0, x1, y0, y1 =>
      decide (x0 ≤ s ∧ s ≤ x1) && l.chk cs x0 s y0 y1 && r.chk cs s x1 y0 y1
  | .sy s l r, x0, x1, y0, y1 =>
      decide (y0 ≤ s ∧ s ≤ y1) && l.chk cs x0 x1 y0 s && r.chk cs x0 x1 s y1

/-- **`planOK`**: the closed-cover test of the strip `[1, 11/2] × [16, 320]` -/
def planOK (sk : Skel) (cs : List Chunk) : Bool :=
  sk.chk cs 1 (11 / 2) 16 320 && cs.all ChunkOK

theorem Skel.chk_sound (Lt : P3Lists) (cs : List Chunk) (hcs : ∀ c ∈ cs, ChunkOK c = true)
    (ht : ∀ c ∈ cs, ∀ b ∈ c.2.tiles, TileCov b) : ∀ (sk : Skel) (x0 x1 y0 y1 : ℚ),
    sk.chk cs x0 x1 y0 y1 = true → ∀ w : Fin 7 → ℝ, Monotone w → (∀ i, 1 ≤ w i) →
    (x0 : ℝ) ≤ w 0 → w 0 ≤ (x1 : ℝ) → (y0 : ℝ) ≤ w 1 → w 1 ≤ (y1 : ℝ) → Covered 2 (delta 7) w := by
  intro sk
  induction sk with
  | ref k =>
    intro x0 x1 y0 y1 h w hm hw g0 g1 g2 g3
    simp only [Skel.chk] at h
    cases hk : cs[k]? with
    | none => rw [hk] at h; simp at h
    | some c =>
      rw [hk] at h
      simp only [decide_eq_true_eq] at h
      obtain ⟨q0, q1, q2, q3⟩ := h
      have hmem : c ∈ cs := List.mem_of_getElem? hk
      have r0 : (c.1.x0 : ℝ) ≤ (x0 : ℝ) := (Rat.cast_le (K := ℝ)).2 q0
      have r1 : (x1 : ℝ) ≤ (c.1.x1 : ℝ) := (Rat.cast_le (K := ℝ)).2 q1
      have r2 : (c.1.y0 : ℝ) ≤ (y0 : ℝ) := (Rat.cast_le (K := ℝ)).2 q2
      have r3 : (y1 : ℝ) ≤ (c.1.y1 : ℝ) := (Rat.cast_le (K := ℝ)).2 q3
      exact Tree.chk_sound Lt c.2 c.1.x0 c.1.x1 c.1.y0 c.1.y1 (hcs c hmem) (ht c hmem) w hm hw
        (by linarith) (by linarith) (by linarith) (by linarith)
  | sx s l r ihl ihr =>
    intro x0 x1 y0 y1 h w hm hw g0 g1 g2 g3
    simp only [Skel.chk, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨hs0, hs1⟩, hl⟩, hr⟩ := h
    rcases le_total (w 0) (s : ℝ) with hle | hge
    · exact ihl x0 s y0 y1 hl w hm hw g0 hle g2 g3
    · exact ihr s x1 y0 y1 hr w hm hw hge g1 g2 g3
  | sy s l r ihl ihr =>
    intro x0 x1 y0 y1 h w hm hw g0 g1 g2 g3
    simp only [Skel.chk, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨hs0, hs1⟩, hl⟩, hr⟩ := h
    rcases le_total (w 1) (s : ℝ) with hle | hge
    · exact ihl x0 x1 y0 s hl w hm hw g0 g1 g2 hle
    · exact ihr x0 x1 s y1 hr w hm hw g0 g1 hge g3

/-- **`plan_union`**: a plan passing `planOK`, with all its TILE boxes `TileCov`, covers the whole strip
`w 0 < 11/2`, `16 ≤ w 1 < 320` (closed cover; the open upper ends are weaker). -/
theorem plan_union (Lt : P3Lists) (sk : Skel) (cs : List Chunk) (hp : planOK sk cs = true)
    (ht : ∀ c ∈ cs, ∀ b ∈ c.2.tiles, TileCov b) :
    Delta5.K7.CovOn (fun w => w 0 < 11 / 2 ∧ 16 ≤ w 1 ∧ w 1 < 320) := by
  unfold planOK at hp
  simp only [Bool.and_eq_true, List.all_eq_true] at hp
  obtain ⟨hsk, hcs⟩ := hp
  intro w hm hw ⟨h0, h1, h2⟩
  refine Skel.chk_sound Lt cs hcs ht sk 1 (11 / 2) 16 320 hsk w hm hw ?_ ?_ ?_ ?_
  · push_cast; exact hw 0
  · push_cast; linarith
  · push_cast; exact h1
  · push_cast; linarith

end Delta5.P3
