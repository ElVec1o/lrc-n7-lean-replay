import LRSpectrumFull.Delta5.N7K4.Fast

/-!
# N7K4.FastEq: the raw-primitive checker `Fast.chk` equals `Core.chk`

Core Lean only (no Mathlib).  Each function of `Fast` is the corresponding function of `Core` with the
`HAdd/HMul/HDiv/HMod/HPow/HSub` instances unfolded to `Nat.add/mul/div/mod/pow/sub`; the non-recursive ones agree by `rfl`,
the recursive ones by induction.
-/

namespace Delta5.N7K4.Fast

theorem eP_eq : Fast.eP = Delta5.N7K4.eP := rfl
theorem eQ_eq : Fast.eQ = Delta5.N7K4.eQ := rfl
theorem mkE_eq : Fast.mkE = Delta5.N7K4.mkE := rfl
theorem redE_eq : Fast.redE = Delta5.N7K4.redE := rfl
theorem mulE_eq : Fast.mulE = Delta5.N7K4.mulE := rfl
theorem dig_eq : Fast.dig = Delta5.N7K4.dig := rfl
theorem ent_eq : Fast.ent = Delta5.N7K4.ent := rfl
theorem setd_eq : Fast.setd = Delta5.N7K4.setd := rfl
theorem kfOf_eq : Fast.kfOf = Delta5.N7K4.kfOf := rfl
theorem cOf_eq : Fast.cOf = Delta5.N7K4.cOf := rfl
theorem relB_eq : Fast.relB = Delta5.N7K4.relB := rfl
theorem shapeOK_eq : Fast.shapeOK = Delta5.N7K4.shapeOK := rfl

theorem applyIdx_eq : Fast.applyIdx = Delta5.N7K4.applyIdx := by
  funext Mo i j c M idx
  induction idx generalizing M with
  | nil => rfl
  | cons k ks ih => simp only [Fast.applyIdx, Delta5.N7K4.applyIdx]; exact ih _

theorem Wl_eq : Fast.Wl = Delta5.N7K4.Wl := by
  funext Kf c g r
  induction g with
  | zero => rfl
  | succ g ih => simp only [Fast.Wl, Delta5.N7K4.Wl, ih]; rfl

theorem wsig_eq : Fast.wsig = Delta5.N7K4.wsig := by
  funext M i k0 W
  induction W generalizing k0 with
  | nil => rfl
  | cons w W ih => simp only [Fast.wsig, Delta5.N7K4.wsig, ih]; rfl

theorem allLt_eq : Fast.allLt = Delta5.N7K4.allLt := by
  funext P n
  induction n with
  | zero => rfl
  | succ n ih => simp only [Fast.allLt, Delta5.N7K4.allLt, ih]

theorem pairOK_eq : Fast.pairOK = Delta5.N7K4.pairOK := rfl
theorem rowOK_eq : Fast.rowOK = Delta5.N7K4.rowOK := by
  funext D Kf st M ms W s i
  simp only [Fast.rowOK, Delta5.N7K4.rowOK, wsig_eq, allLt_eq, pairOK_eq]

theorem capsOK_eq : Fast.capsOK = Delta5.N7K4.capsOK := by
  funext D Kf c st M r g k0
  induction g generalizing k0 with
  | zero => rfl
  | succ g ih => simp only [Fast.capsOK, Delta5.N7K4.capsOK, ih, wsig_eq, Wl_eq]; rfl


theorem leafOK_eq : Fast.leafOK = Delta5.N7K4.leafOK := by
  funext D M f g ms
  simp only [Fast.leafOK, Delta5.N7K4.leafOK, rowOK_eq, capsOK_eq, kfOf_eq, cOf_eq, shapeOK_eq, allLt_eq, Wl_eq]
  rfl

theorem go_eq (D : Nat) : ∀ n M s H, Fast.go D n M s H = Delta5.N7K4.go D n M s H := by
  intro n
  induction n with
  | zero => intro M s H; rfl
  | succ n ih =>
    intro M s H
    simp only [Fast.go, Delta5.N7K4.go]
    split
    · simp only [ih, applyIdx_eq, redE_eq]; rfl
    · simp only [leafOK_eq]; rfl
    · rfl
    · rename_i hn1 hn2 hn3
      split <;> first | rfl | (exfalso; first | exact hn1 _ _ _ _ _ _ rfl | exact hn2 _ _ _ rfl | exact hn3 _ rfl)

theorem chk_eq : Fast.chk = Delta5.N7K4.chk := by
  funext D M H s
  simp only [Fast.chk, Delta5.N7K4.chk, go_eq]
  rfl

end Delta5.N7K4.Fast
