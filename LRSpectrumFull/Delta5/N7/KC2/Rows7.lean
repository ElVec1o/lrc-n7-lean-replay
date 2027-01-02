import Mathlib
import LRSpectrumFull.Delta5.N7.KC2.Rows6

/-!
# N7.KC2.Rows7: the `bad` accumulator of the four identity loops is an OR (KC2_IMPL round 2, 2027-01-02)
`loopX ... bad = bad ||| loopX ... 0`, hence `loopA ... bad = 0` gives `bad = 0` and `loopA ... 0 = 0`.
-/

namespace KC2
open Delta5.N7acc Delta5.N7acc.Q Delta5.N7acc.M1

lemma zero_lor' (a : ℕ) : Nat.lor 0 a = a := Nat.zero_or a

lemma rec_or_gen (base : ℕ → ℕ → ℕ) (hbase : ∀ CUR bad, base CUR bad = Nat.lor bad (base CUR 0))
    (sh b : ℕ → ℕ → ℕ) (n : ℕ) : ∀ CUR bad : ℕ,
    Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) base (fun t ih CUR bad => ih (sh t CUR) (Nat.lor bad (b t CUR))) n CUR bad
      = Nat.lor bad (Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) base (fun t ih CUR bad => ih (sh t CUR) (Nat.lor bad (b t CUR))) n CUR 0) := by
  induction n with
  | zero => intro CUR bad; exact hbase CUR bad
  | succ n ih =>
    intro CUR bad
    show Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) base (fun t ih CUR bad => ih (sh t CUR) (Nat.lor bad (b t CUR))) n (sh n CUR) (Nat.lor bad (b n CUR))
      = Nat.lor bad (Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) base (fun t ih CUR bad => ih (sh t CUR) (Nat.lor bad (b t CUR))) n (sh n CUR) (Nat.lor 0 (b n CUR)))
    rw [ih, ih (sh n CUR) (Nat.lor 0 (b n CUR)), zero_lor', lor_assoc']

lemma loopV_or (kp : KC2.Par) (K VT nval CUR bad : ℕ) :
    loopV kp K VT nval CUR bad = Nat.lor bad (loopV kp K VT nval CUR 0) :=
  rec_or_gen (fun _ bad => bad) (fun _ bad => by simp) _ _ nval CUR bad

lemma loopC_or (kp : KC2.Par) (K WT VT AS BS m nB nval cnt CUR bad : ℕ) :
    loopC kp K WT VT AS BS m nB nval cnt CUR bad = Nat.lor bad (loopC kp K WT VT AS BS m nB nval cnt CUR 0) :=
  rec_or_gen (fun CUR bad => loopV kp K VT nval CUR bad) (fun CUR bad => loopV_or kp K VT nval CUR bad) _ _ cnt CUR bad

lemma loopB_or (kp : KC2.Par) (K WT VT AS BS m nA nB nval CUR bad : ℕ) :
    loopB kp K WT VT AS BS m nA nB nval CUR bad = Nat.lor bad (loopB kp K WT VT AS BS m nA nB nval CUR 0) :=
  rec_or_gen (fun CUR bad => loopC kp K WT VT AS BS m nB nval (Nat.mul nA nB) CUR bad)
    (fun CUR bad => loopC_or kp K WT VT AS BS m nB nval _ CUR bad) _ _ m CUR bad

lemma loopA_or (kp : KC2.Par) (K WT VT AS BS m nA nB nval CUR bad : ℕ) :
    loopA kp K WT VT AS BS m nA nB nval CUR bad = Nat.lor bad (loopA kp K WT VT AS BS m nA nB nval CUR 0) :=
  rec_or_gen (fun CUR bad => loopB kp K WT VT AS BS m nA nB nval CUR bad)
    (fun CUR bad => loopB_or kp K WT VT AS BS m nA nB nval CUR bad) _ _ m CUR bad

lemma loopA_zero_of (kp : KC2.Par) (K WT VT AS BS m nA nB nval CUR bad : ℕ)
    (h : loopA kp K WT VT AS BS m nA nB nval CUR bad = 0) :
    bad = 0 ∧ loopA kp K WT VT AS BS m nA nB nval CUR 0 = 0 := by
  rw [loopA_or] at h
  exact lor_zero _ _ h

end KC2
