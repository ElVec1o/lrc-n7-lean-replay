import Mathlib
import LRSpectrumFull.Delta5.N7.KC2.Rows5

/-!
# N7.KC2.Rows6: `jvZero` against the production `Q.jvZero` (KC2_IMPL round 2, 2027-01-02)
-/

namespace KC2
open Delta5.N7acc Delta5.N7acc.Q Delta5.N7acc.M1

def zLoop (kp : KC2.Par) (K AS BS k w nA nB cnt CUR bad r : ℕ) : ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun l VT => rowsStart kp K AS BS k w nA nB CUR l VT (Nat.pred cnt) bad)
    (fun t ih l VT =>
      ih (Nat.add (Nat.mul 2 l) (Nat.shiftLeft 2 (Nat.mul kp.W (Nat.sub kp.n1 (Nat.sub (Nat.pred cnt) t)))))
         (Nat.add VT (Nat.shiftLeft
            (Nat.sub (Nat.add kp.Z (Nat.shiftLeft kp.scm2 (Nat.mul kp.W (Nat.sub kp.n1 (Nat.sub (Nat.pred cnt) t))))) l)
            (Nat.mul kp.RS (Nat.pred (Nat.sub (Nat.pred cnt) t))))))
    r

lemma jvZero_eq_zLoop (kp : KC2.Par) (K AS BS k w nA nB cnt CUR bad : ℕ) :
    jvZero kp K AS BS k w nA nB cnt CUR bad =
      zLoop kp K AS BS k w nA nB cnt CUR bad (Nat.pred cnt)
        (Nat.shiftLeft (Nat.mul 2 (Nat.sub 1 (Nat.sub 1 cnt))) (Nat.mul kp.W kp.n1)) 0 := rfl

lemma jvZero_cnt (q : Q.Par) (n sN : ℕ) : ∀ s, 1 ≤ s → (Q.jvZero q n sN s).2.2 = s - 1 := by
  intro s
  induction s with
  | zero => intro h; omega
  | succ s ih =>
    intro _
    rcases Nat.eq_zero_or_pos s with rfl | hs
    · rfl
    · rw [jvZero_succ]
      obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
      have := ih hs
      show Nat.succ (Q.jvZero q n sN (s' + 1)).2.2 = s' + 1 + 1 - 1
      rw [this]; omega

lemma jvZero_step (q : Q.Par) (n sN s : ℕ) (hs : 1 ≤ s) :
    Q.jvZero q n sN (s + 1) =
      (Nat.add (Nat.mul 2 (Q.jvZero q n sN s).1) (Nat.mul 2 (unitQ q (rhoI (n - s)))),
       Nat.add (Q.jvZero q n sN s).2.1
         (Nat.shiftLeft (Nat.add (Nat.sub (Nat.add q.bones (Nat.mul (Nat.sub sN 2) (unitQ q (rhoI (n - s))))) (Q.jvZero q n sN s).1) q.XL)
           (Nat.mul q.RS (Q.jvZero q n sN s).2.2)),
       Nat.succ (Q.jvZero q n sN s).2.2) := by
  obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
  rw [jvZero_succ]
  rfl

lemma zLoop_spec (kp : KC2.Par) (q : Q.Par) (hq : PF q) (hc : Compat kp q) (n sN : ℕ) (hn1 : kp.n1 = n - 1)
    (hscm2 : kp.scm2 = sN - 2) (K AS BS k w nA nB cnt CUR bad : ℕ)
    (hb : ∀ s, 1 ≤ s → s + 1 ≤ cnt → (Q.jvZero q n sN s).1 ≤ q.bones) :
    ∀ r, r + 1 ≤ cnt →
      zLoop kp K AS BS k w nA nB cnt CUR bad r (Q.jvZero q n sN (cnt - r)).1 (Q.jvZero q n sN (cnt - r)).2.1
        = rowsStart kp K AS BS k w nA nB CUR (Q.jvZero q n sN cnt).1 (Q.jvZero q n sN cnt).2.1 (Nat.pred cnt) bad := by
  intro r
  induction r with
  | zero => intro _; rfl
  | succ r ih =>
    intro hr
    have hs1 : 1 ≤ cnt - (r + 1) := by omega
    have hstate := jvZero_step q n sN (cnt - (r + 1)) hs1
    have hcnt := jvZero_cnt q n sN (cnt - (r + 1)) hs1
    have hsub : Nat.sub (Nat.pred cnt) r = cnt - (r + 1) := by simp only [Nat.pred_eq_sub_one, Nat.sub_eq]; omega
    have hpos : cnt - (r + 1) + 1 = cnt - r := by omega
    rw [hpos] at hstate
    have hbd := hb (cnt - (r + 1)) hs1 (by omega)
    have hstep : zLoop kp K AS BS k w nA nB cnt CUR bad (r + 1) (Q.jvZero q n sN (cnt - (r + 1))).1 (Q.jvZero q n sN (cnt - (r + 1))).2.1 =
        zLoop kp K AS BS k w nA nB cnt CUR bad r
          (Nat.add (Nat.mul 2 (Q.jvZero q n sN (cnt - (r + 1))).1)
            (Nat.shiftLeft 2 (Nat.mul kp.W (Nat.sub kp.n1 (Nat.sub (Nat.pred cnt) r)))))
          (Nat.add (Q.jvZero q n sN (cnt - (r + 1))).2.1 (Nat.shiftLeft
            (Nat.sub (Nat.add kp.Z (Nat.shiftLeft kp.scm2 (Nat.mul kp.W (Nat.sub kp.n1 (Nat.sub (Nat.pred cnt) r))))) (Q.jvZero q n sN (cnt - (r + 1))).1)
            (Nat.mul kp.RS (Nat.pred (Nat.sub (Nat.pred cnt) r))))) := rfl
    rw [hstep, hsub]
    have hen : rhoI (n - (cnt - (r + 1))) = Nat.sub kp.n1 (cnt - (r + 1)) := by
      unfold rhoI; rw [hn1]; simp only [Nat.sub_eq]; omega
    have e1 : Nat.shiftLeft 2 (Nat.mul kp.W (Nat.sub kp.n1 (cnt - (r + 1)))) = Nat.mul 2 (unitQ q (rhoI (n - (cnt - (r + 1))))) := by
      rw [hc.hW, shl_unit, hen]; rfl
    have e2 : Nat.shiftLeft kp.scm2 (Nat.mul kp.W (Nat.sub kp.n1 (cnt - (r + 1)))) =
        Nat.mul (Nat.sub sN 2) (unitQ q (rhoI (n - (cnt - (r + 1))))) := by
      rw [hc.hW, shl_unit, hen, hscm2]; rfl
    have hpred : Nat.pred (cnt - (r + 1)) = (Q.jvZero q n sN (cnt - (r + 1))).2.2 := by
      rw [hcnt]; simp only [Nat.pred_eq_sub_one]
    rw [e1, e2, (show kp.Z = Nat.add q.bones q.XL from hc.hZ), hc.hRS, hpred]
    have e3 := sub_aux q.bones q.XL (Nat.mul (Nat.sub sN 2) (unitQ q (rhoI (n - (cnt - (r + 1)))))) (Q.jvZero q n sN (cnt - (r + 1))).1 hbd
    rw [e3]
    have := ih (by omega)
    rw [hstate] at this
    exact this

end KC2
