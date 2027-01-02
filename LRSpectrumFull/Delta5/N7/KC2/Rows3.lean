import Mathlib
import LRSpectrumFull.Delta5.N7.KC2.Rows2

/-!
# N7.KC2.Rows3: the `loopRows` recursion as a closed sum (KC2_IMPL round 2, 2027-01-02)
-/

namespace KC2
open Delta5.N7acc Delta5.N7acc.Q Delta5.N7acc.M1

/-- `loopRows` with the recursion major premise as a separate argument (the body only mentions `m`, `jf`, `jj`, `c0`) -/
def loopRows' (p : KC2.Par) (K VT AS BS m nA nB nval jf jj c0 n : ℕ) : ℕ → ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Nat) (fun CUR WT bad => loopA p K WT VT AS BS m nA nB nval CUR bad)
    (fun t ih CUR WT bad =>
      (fun Lt : Nat => ih (Nat.shiftRight CUR 16)
        (Nat.add (Nat.add WT (Nat.shiftLeft Lt (Nat.mul p.RS (Nat.succ t))))
          (Nat.shiftLeft (Nat.sub (Nat.add Lt (Nat.shiftLeft p.scm2 (Nat.mul p.W (Nat.succ t)))) jf) (Nat.mul p.RS (Nat.add m (Nat.succ t)))))
        (Nat.lor bad (Nat.sub (Nat.add (Nat.mul p.sc (Nat.mod CUR 65536)) c0) p.QLIM)))
      (LtE p jj t (Nat.mod CUR 65536)))
    n

lemma loopRows_eq (p : KC2.Par) (K VT AS BS k m nA nB nval jf jj c0 CUR WT bad : ℕ) :
    loopRows p K VT AS BS k m nA nB nval jf jj c0 CUR WT bad = loopRows' p K VT AS BS m nA nB nval jf jj c0 k CUR WT bad := rfl

lemma lor_assoc' (a b c : ℕ) : Nat.lor (Nat.lor a b) c = Nat.lor a (Nat.lor b c) := Nat.lor_assoc a b c

lemma shr_shr (a m n : ℕ) : Nat.shiftRight (Nat.shiftRight a m) n = Nat.shiftRight a (m + n) := (Nat.shiftRight_add a m n).symm

lemma fld_zero (S : ℕ) : fld S 0 = Nat.mod S 65536 := by unfold fld; simp

lemma fld_shr (S i : ℕ) : fld (Nat.shiftRight S 16) i = fld S (i + 1) := by
  unfold fld
  simp only [Nat.mul_eq]
  rw [shr_shr]
  have : 16 + 16 * i = 16 * (i + 1) := by ring
  rw [this]

/-- the rows added by the first `n` steps, token of step `t` being `tok t` -/
def rowSum (p : KC2.Par) (m jf jj : ℕ) (tok : ℕ → ℕ) (n : ℕ) : ℕ :=
  ∑ t ∈ Finset.range n, (Nat.shiftLeft (LtE p jj t (tok t)) (Nat.mul p.RS (Nat.succ t)) +
    Nat.shiftLeft (UpE p jf (LtE p jj t (tok t)) t) (Nat.mul p.RS (Nat.add m (Nat.succ t))))

lemma loopRows'_spec (p : KC2.Par) (K VT AS BS m nA nB nval jf jj c0 : ℕ) :
    ∀ (n CUR WT bad : ℕ), ∃ g : ℕ,
      loopRows' p K VT AS BS m nA nB nval jf jj c0 n CUR WT bad =
        loopA p K (WT + rowSum p m jf jj (fun t => fld CUR (n - 1 - t)) n) VT AS BS m nA nB nval (Nat.shiftRight CUR (16 * n)) (Nat.lor bad g) ∧
      (g = 0 → ∀ t < n, Nat.sub (Nat.add (Nat.mul p.sc (fld CUR (n - 1 - t))) c0) p.QLIM = 0) := by
  intro n
  induction n with
  | zero =>
    intro CUR WT bad
    refine ⟨0, ?_, fun _ t ht => absurd ht (Nat.not_lt_zero _)⟩
    simp [loopRows', rowSum]
  | succ n ih =>
    intro CUR WT bad
    have hstep : loopRows' p K VT AS BS m nA nB nval jf jj c0 (n + 1) CUR WT bad =
        loopRows' p K VT AS BS m nA nB nval jf jj c0 n (Nat.shiftRight CUR 16)
          (Nat.add (Nat.add WT (Nat.shiftLeft (LtE p jj n (Nat.mod CUR 65536)) (Nat.mul p.RS (Nat.succ n))))
            (Nat.shiftLeft (UpE p jf (LtE p jj n (Nat.mod CUR 65536)) n) (Nat.mul p.RS (Nat.add m (Nat.succ n)))))
          (Nat.lor bad (Nat.sub (Nat.add (Nat.mul p.sc (Nat.mod CUR 65536)) c0) p.QLIM)) := rfl
    rw [hstep]
    obtain ⟨g', h1, h2⟩ := ih (Nat.shiftRight CUR 16) _ (Nat.lor bad (Nat.sub (Nat.add (Nat.mul p.sc (Nat.mod CUR 65536)) c0) p.QLIM))
    refine ⟨Nat.lor (Nat.sub (Nat.add (Nat.mul p.sc (Nat.mod CUR 65536)) c0) p.QLIM) g', ?_, ?_⟩
    · rw [h1]
      have hsum : rowSum p m jf jj (fun t => fld CUR (n + 1 - 1 - t)) (n + 1) =
          rowSum p m jf jj (fun t => fld (Nat.shiftRight CUR 16) (n - 1 - t)) n +
            (Nat.shiftLeft (LtE p jj n (Nat.mod CUR 65536)) (Nat.mul p.RS (Nat.succ n)) +
              Nat.shiftLeft (UpE p jf (LtE p jj n (Nat.mod CUR 65536)) n) (Nat.mul p.RS (Nat.add m (Nat.succ n)))) := by
        unfold rowSum
        rw [Finset.sum_range_succ]
        congr 1
        · apply Finset.sum_congr rfl
          intro t ht
          have ht' := Finset.mem_range.1 ht
          dsimp only
          rw [fld_shr]
          have : n - 1 - t + 1 = n + 1 - 1 - t := by omega
          rw [this]
        · have : n + 1 - 1 - n = 0 := by omega
          dsimp only
          rw [this, fld_zero]
      rw [hsum]
      have e1 : Nat.shiftRight (Nat.shiftRight CUR 16) (16 * n) = Nat.shiftRight CUR (16 * (n + 1)) := by
        rw [shr_shr]; congr 1; ring
      have e2 : Nat.add (Nat.add WT (Nat.shiftLeft (LtE p jj n (Nat.mod CUR 65536)) (Nat.mul p.RS (Nat.succ n))))
            (Nat.shiftLeft (UpE p jf (LtE p jj n (Nat.mod CUR 65536)) n) (Nat.mul p.RS (Nat.add m (Nat.succ n)))) +
          rowSum p m jf jj (fun t => fld (Nat.shiftRight CUR 16) (n - 1 - t)) n
          = WT + (rowSum p m jf jj (fun t => fld (Nat.shiftRight CUR 16) (n - 1 - t)) n +
            (Nat.shiftLeft (LtE p jj n (Nat.mod CUR 65536)) (Nat.mul p.RS (Nat.succ n)) +
              Nat.shiftLeft (UpE p jf (LtE p jj n (Nat.mod CUR 65536)) n) (Nat.mul p.RS (Nat.add m (Nat.succ n))))) := by
        simp only [Nat.add_eq]; ring
      rw [e1, e2, lor_assoc']
    · intro hg t ht
      have hg' : Nat.lor _ _ = 0 := hg
      obtain ⟨hg1, hg2⟩ := lor_zero _ _ hg'
      rcases Nat.lt_succ_iff_lt_or_eq.1 ht with hlt | heq
      · have := h2 hg2 t hlt
        rw [fld_shr] at this
        have e : n - 1 - t + 1 = n + 1 - 1 - t := by omega
        rw [e] at this
        exact this
      · have : n + 1 - 1 - t = 0 := by omega
        rw [this, fld_zero]
        exact hg1

end KC2
