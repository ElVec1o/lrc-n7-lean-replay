import LRSpectrumFull.Delta5.Plan.All.Written.Boxes
import LRSpectrumFull.Delta5.K6.Frame

/-! Tiling.Common (TILING_CHK 2026-12-26): closed-box membership (definitionally the `BoxMem` of `Written/Assembly.lean`
once `Box3.base` of `Written/Hyp.lean` is unfolded) and two helper lemmas. -/
open Delta5.K6

namespace Delta5.Written

/-- the `z_3` condition of a box, spelled out (`= Box3.base b |>.ok`, see `okz_eq`) -/
def Box3.okz (b : Box3) (x : ℝ) : Prop :=
  match b.b3 with
  | none => (b.a3 : ℝ) ≤ x
  | some c => (b.a3 : ℝ) ≤ x ∧ x ≤ (c : ℝ)

/-- same as `Assembly.BoxMem` (there `b.base.ok (w 2)`), with `Box3.okz` for the third coordinate -/
def BoxMemT (b : Box3) (w : Fin 7 → ℝ) : Prop :=
  (b.a1 : ℝ) ≤ w 0 ∧ w 0 ≤ (b.b1 : ℝ) ∧ (b.a2 : ℝ) ≤ w 1 ∧ w 1 ≤ (b.b2 : ℝ) ∧ b.okz (w 2)

/-- the bridge to `Hyp.lean`'s `Box3.base` (that file defines `Box3.base` by the same match) -/
theorem okz_eq (b : Box3) (x : ℝ) :
    b.okz x ↔ (match b.b3 with
      | none => Base.ok (Base.ub b.a3) x
      | some c => Base.ok (Base.bd b.a3 c) x) := by
  unfold Box3.okz
  cases b.b3 <;> rfl

set_option maxRecDepth 100000 in
theorem p1_len : p1Boxes.length = 224 := by rfl
set_option maxRecDepth 100000 in
theorem p2_len : p2Boxes.length = 32 := by rfl

theorem mem_of_get {α : Type} (L : List α) (k : ℕ) (h : k < L.length) (b : α) (e : L[k] = b) : b ∈ L := by
  subst e; exact List.getElem_mem h

theorem mk_mem (b : Box3) (w : Fin 7 → ℝ) (h1 : (b.a1 : ℝ) ≤ w 0) (h2 : w 0 ≤ (b.b1 : ℝ))
    (h3 : (b.a2 : ℝ) ≤ w 1) (h4 : w 1 ≤ (b.b2 : ℝ)) (h5 : b.okz (w 2)) : BoxMemT b w :=
  ⟨h1, h2, h3, h4, h5⟩

end Delta5.Written
