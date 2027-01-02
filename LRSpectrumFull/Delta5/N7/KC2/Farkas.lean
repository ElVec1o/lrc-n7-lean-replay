import Mathlib
import LRSpectrumFull.Delta5.N7.KC2.Cut

/-!
# N7.KC2.Farkas: STEP 2, soundness of the KC2 lemma check `fkBad` (KC2_IMPL, 2027-01-02)

* `fkQ_of_fkBad`: `fkBad kp T G F = 0` (with `G < XL`) implies `F mod 4 = 1` and the production check `fkQ p T G F = true`.
  The differences are exactly the ones named in the KC2 report: OR-ed checks instead of a conjunction, a digit read by
  `(T &&& ((X-1) <<< k)) >>> k` instead of `(T >>> k) % X`, and the shifts `S1 S2 S3` instead of chained shifts.
* `lem_step_ok`: the KC2 lemma token keeps the stack invariant `KOK`, by reduction to the production `lemR_ok`
  (`lemR p T K (r <<< 32) = some K'` for the row `r = tok >>> 35`).
-/

namespace KC2
open Delta5.N7acc Delta5.N7acc.Q

lemma X_eq_pow (p : Q.Par) (hp : PF p) : p.X = 2 ^ p.RS := by
  rw [hp.hX, hp.hRS, pow_mul]

/-- a mask read equals the mod/shift read -/
lemma digit_eq (p : Q.Par) (hp : PF p) (T k : ℕ) :
    Nat.shiftRight (Nat.land T (Nat.shiftLeft (p.X - 1) k)) k = Nat.mod (Nat.shiftRight T k) p.X := by
  rw [X_eq_pow p hp]
  apply Nat.eq_of_testBit_eq
  intro i
  show ((T &&& ((2 ^ p.RS - 1) <<< k)) >>> k).testBit i = ((T >>> k) % 2 ^ p.RS).testBit i
  rw [Nat.testBit_shiftRight, Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_mod_two_pow,
    Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one]
  simp [Bool.and_comm]

/-- the pair loop of `fkBad` with an arbitrary continuation `k` on the accumulated sum -/
def lp (kp : KC2.Par) (T : ℕ) (k : ℕ → ℕ) (nn : ℕ) : ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun _ q => k q)
    (fun _ ih Fp q =>
      ih (Nat.shiftRight Fp kp.PB)
        (Nat.add q (Nat.mul (Nat.shiftRight (Nat.mod Fp kp.PM) kp.IB)
          (Nat.shiftRight (Nat.land T (Nat.shiftLeft kp.Xm1 (Nat.mul (Nat.mod (Nat.mod Fp kp.PM) kp.IM) kp.RS)))
            (Nat.mul (Nat.mod (Nat.mod Fp kp.PM) kp.IM) kp.RS)))))
    nn

lemma lp_eq (kp : KC2.Par) (p : Q.Par) (hp : PF p) (hc : Compat kp p) (T : ℕ) (k : ℕ → ℕ) :
    ∀ nn Fp q, lp kp T k nn Fp q = k (plq p T nn Fp q) := by
  intro nn
  induction nn with
  | zero => intro Fp q; rfl
  | succ n ih =>
    intro Fp q
    have e1 : lp kp T k (n + 1) Fp q = lp kp T k n (Nat.shiftRight Fp kp.PB)
        (Nat.add q (Nat.mul (Nat.shiftRight (Nat.mod Fp kp.PM) kp.IB)
          (Nat.shiftRight (Nat.land T (Nat.shiftLeft kp.Xm1 (Nat.mul (Nat.mod (Nat.mod Fp kp.PM) kp.IM) kp.RS)))
            (Nat.mul (Nat.mod (Nat.mod Fp kp.PM) kp.IM) kp.RS)))) := rfl
    have e2 : plq p T (n + 1) Fp q = plq p T n (Nat.shiftRight Fp p.PB)
        (Nat.add q (Nat.mul (Nat.shiftRight (Nat.mod Fp p.PM) p.IB)
          (Nat.mod (Nat.shiftRight T (Nat.mul (Nat.mod (Nat.mod Fp p.PM) p.IM) p.RS)) p.X))) := rfl
    rw [e1, e2, ih]
    simp only [hc.hPB, hc.hPM, hc.hIB, hc.hIM, hc.hRS, hc.hXm1, digit_eq p hp]

lemma fkBad_eq (kp : KC2.Par) (T G F : ℕ) :
    fkBad kp T G F = lp kp T (fun q => fkFin kp G F (Nat.mod (Nat.shiftRight F 2) kp.DM)
      (Nat.mod (Nat.shiftRight F kp.S3) kp.XL) q) (Nat.mod (Nat.shiftRight F kp.S1) 256) (Nat.shiftRight F kp.S2) 0 := rfl

lemma lt_of_shr_zero (x n : ℕ) (h : Nat.shiftRight x n = 0) : x < 2 ^ n := by
  rw [shr_eq, Nat.div_eq_zero_iff] at h
  rcases h with h0 | h0
  · exact absurd h0 (by positivity)
  · exact h0

theorem fkQ_of_fkBad (kp : KC2.Par) (p : Q.Par) (hp : PF p) (hc : Compat kp p) (T G F : ℕ) (hG : G < p.XL)
    (h : fkBad kp T G F = 0) : Nat.mod F 4 = 1 ∧ fkQ p T G F = true := by
  rw [fkBad_eq, lp_eq kp p hp hc] at h
  have hS1 : Nat.shiftRight F kp.S1 = Nat.shiftRight (Nat.shiftRight F 2) p.MB := by
    rw [hc.hS1]; exact Nat.shiftRight_add F 2 p.MB
  have hS2 : Nat.shiftRight F kp.S2 = Nat.shiftRight (Nat.shiftRight (Nat.shiftRight (Nat.shiftRight F 2) p.MB) 8) p.WL := by
    rw [hc.hS2]
    show F >>> (2 + p.MB + 8 + p.WL) = F >>> 2 >>> p.MB >>> 8 >>> p.WL
    rw [Nat.shiftRight_add, Nat.shiftRight_add, Nat.shiftRight_add]
  have hS3 : Nat.shiftRight F kp.S3 = Nat.shiftRight (Nat.shiftRight (Nat.shiftRight F 2) p.MB) 8 := by
    rw [hc.hS3]
    show F >>> (2 + p.MB + 8) = F >>> 2 >>> p.MB >>> 8
    rw [Nat.shiftRight_add, Nat.shiftRight_add]
  rw [hS1, hS2, hS3] at h
  unfold fkFin at h
  simp only [hc.hhiG, hc.hhiN, hc.hHones, hc.hHh, hc.hbeta, hc.hones, hc.hWL, hc.hB, hc.hBm1, hc.hXL, hc.hDM] at h
  obtain ⟨h1, h7⟩ := lor_zero _ _ h
  obtain ⟨h2, h6⟩ := lor_zero _ _ h1
  obtain ⟨h3, h5⟩ := lor_zero _ _ h2
  obtain ⟨h4, h4'⟩ := lor_zero _ _ h3
  obtain ⟨h5', h3'⟩ := lor_zero _ _ h4
  obtain ⟨hA, hB⟩ := lor_zero _ _ h5'
  have hc1 : Nat.mod F 4 = 1 := Nat.xor_eq_zero_iff.1 h7
  refine ⟨hc1, ?_⟩
  have hXE := XL_eq_pow p hp
  have hXE := XL_eq_pow p hp
  unfold fkQ
  simp only [pairLoopQ_eq, Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq, Nat.blt_eq, Nat.ble_eq, if_pos hc1]
  refine ⟨⟨⟨⟨⟨⟨⟨Or.inl hc1, ?_⟩, hG⟩, hA⟩, hB⟩, ?_⟩, Nat.xor_eq_zero_iff.1 h3'⟩, ?_⟩
  · have : 1 - ((F.shiftRight 2).mod p.DM) = 0 := h6
    omega
  · exact Nat.sub_eq_zero_iff_le.1 h5
  · exact lt_of_lt_of_eq (lt_of_shr_zero _ _ h4') hXE.symm

/-- `caseLem`'s fact: the KC2 check gives the Farkas fact on the cell (`c = 1` only) -/
theorem fkBad_sound (kp : KC2.Par) (p : Q.Par) (hp : PF p) (hc : Compat kp p) (T G F : ℕ) (hT : ValidT p T)
    (hG : G < p.XL) (h : fkBad kp T G F = 0) :
    Nat.mod F 4 = 1 ∧ ∀ x, Box x → CellT p T x → 0 ≤ evalRow (p.L - 1) (decRow p G) x := by
  obtain ⟨hc1, hq⟩ := fkQ_of_fkBad kp p hp hc T G F hG h
  exact ⟨hc1, fkQ_sound p hp T G F hT hq⟩

/-- the lemma token of KC2 (`caseLem`): with `r = tok >>> 35`, `G = r mod XL`, `F = tok >>> S0`, the pushed stack
`K 2^RS + (G + XL)` still satisfies `KOK` (reduction to the production `lemR_ok`) -/
theorem lem_step_ok (kp : KC2.Par) (p : Q.Par) (hp : PF p) (hc : Compat kp p) (T K tok : ℕ)
    (hT : ValidT p T) (hK : KOK p T K)
    (h : fkBad kp T (Nat.mod (Nat.shiftRight tok 35) kp.XL) (Nat.shiftRight tok kp.S0) = 0) :
    KOK p T (Nat.add (Nat.shiftLeft K kp.RS) (Nat.add (Nat.mod (Nat.shiftRight tok 35) kp.XL) kp.XL)) := by
  have hXpos : 0 < p.XL := by rw [hp.hXL]; positivity
  have hF : Nat.shiftRight tok kp.S0 = Nat.shiftRight (Nat.shiftRight tok 35) p.WL := by
    rw [hc.hS0]; exact Nat.shiftRight_add tok 35 p.WL
  rw [hF, hc.hXL] at h
  have hG : Nat.mod (Nat.shiftRight tok 35) p.XL < p.XL := Nat.mod_lt _ hXpos
  obtain ⟨hc1, hq⟩ := fkQ_of_fkBad kp p hp hc T _ _ hG h
  rw [hc.hXL, hc.hRS]
  set r := Nat.shiftRight tok 35 with hr
  have hH1 : Nat.shiftRight (Nat.shiftLeft r 32) 32 = r := by
    rw [shr_eq, shl_eq]; exact Nat.mul_div_cancel r (by positivity)
  have hl : lemR p T K (Nat.shiftLeft r 32) = some (Nat.add (Nat.shiftLeft K p.RS) (Nat.add (Nat.mod r p.XL) p.XL)) := by
    unfold lemR
    simp only [hH1]
    rw [if_pos]
    simp only [Bool.and_eq_true, Nat.beq_eq]
    exact ⟨hc1, hq⟩
  exact lemR_ok p hp T K _ _ hT hK hl

end KC2

#print axioms KC2.fkQ_of_fkBad
#print axioms KC2.fkBad_sound
#print axioms KC2.lem_step_ok
