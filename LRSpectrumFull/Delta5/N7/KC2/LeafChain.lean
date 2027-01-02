import Mathlib
import LRSpectrumFull.Delta5.N7.KC2.LeafLoops

/-!
# N7.KC2.LeafChain: the dominance chain of the KC2 leaf, semantic (KC2_IMPL, 2027-01-02)

`idChain_sound`: if `loopA` returns `0` and the tables `WT` (lows in digits `0..m-1`, ups-minus-jump in digits `m..2m-1`) and `VT` (validity rows) carry genuine rows, then every
low is `<=` every up-minus-jump on the cell, and every validity row is `>= 0`.  This is the whole semantic content of `chkA/chkB/chkC/leafRAux` (RD) for KC2.
NOT proved: that the tables built by `loopRows/jvPos/jvZero/rowsStart` carry the rows of the witness `k0 H bid k w ms` (obligation LEAF-B in REPORT.md).
-/

namespace KC2
open Delta5.N7acc Delta5.N7acc.Q Delta5.N7acc.M1

lemma id2_rows (p : Q.Par) (hp : PF p) (T K' s : ℕ) (hK : KOK p T K') (r1 r2 : List ℤ) (f1 : RowFit p r1) (f2 : RowFit p r2)
    (h : dgT p K' s + rowNatQ p r1 = rowNatQ p r2 + (p.bones + p.XL)) :
    ∀ x, Box x → CellT p T x → evalRow (p.L - 1) r1 x ≤ evalRow (p.L - 1) r2 x := by
  intro x hx hc
  have := id2_sound p hp T K' s _ _ hK (validRow_rowNatQ p hp r1 f1) (validRow_rowNatQ p hp r2 f2) h x hx hc
  rwa [decRow_rowNatQ p hp r1 f1, decRow_rowNatQ p hp r2 f2] at this

theorem idChain_sound (p : Q.Par) (hp : PF p) (kp : KC2.Par) (hc : Compat kp p) (hz2 : kp.Z2 = 2 * (p.bones + p.XL))
    (T K' : ℕ) (hK : KOK p T K') (WT VT AS BS m nA nB nval CUR : ℕ) (Lr Ur Vr : ℕ → List ℤ)
    (hL : ∀ i < m, dgT p WT i = rowNatQ p (Lr i) ∧ RowFit p (Lr i))
    (hU : ∀ i < m, dgT p WT (m + i) = rowNatQ p (Ur i) ∧ RowFit p (Ur i))
    (hV : ∀ i < nval, dgT p VT i = rowNatQ p (Vr i) ∧ RowFit p (Vr i))
    (h : loopA kp K' WT VT AS BS m nA nB nval CUR 0 = 0) :
    ∀ x, Box x → CellT p T x →
      (∀ a < m, ∀ b < m, evalRow (p.L - 1) (Lr a) x ≤ evalRow (p.L - 1) (Ur b) x) ∧
      ∀ i < nval, 0 ≤ evalRow (p.L - 1) (Vr i) x := by
  obtain ⟨hA, hB, hC, hVf⟩ := loopA_facts p K' kp hp hc hz2 WT VT AS BS m nA nB nval CUR h
  intro x hx hcell
  refine ⟨fun a ha b hb => ?_, fun i hi => ?_⟩
  · obtain ⟨i, s, hi, e1⟩ := hA a ha
    obtain ⟨j, s', hj, e2⟩ := hB b hb
    have hnB : 0 < nB := by omega
    have hnA : 0 < nA := by omega
    -- A* entry `i` is `< m`
    obtain ⟨hAi, -, -⟩ := hC (nB * i) (by nlinarith)
    have hd0 : nB * i / nB = i := Nat.mul_div_cancel_left i hnB
    rw [hd0] at hAi
    -- B* entry `j` is `< m`
    obtain ⟨-, hBj, -⟩ := hC j (by nlinarith)
    have hj1 : j % nB = j := Nat.mod_eq_of_lt hj
    rw [hj1] at hBj
    -- core pair
    have hqlt : nB * i + j < nA * nB := by nlinarith
    obtain ⟨-, -, s'', e3⟩ := hC (nB * i + j) hqlt
    have hdiv : (nB * i + j) / nB = i := by
      rw [Nat.mul_add_div hnB, Nat.div_eq_of_lt hj]; simp
    have hmod : (nB * i + j) % nB = j := by
      rw [Nat.mul_add_mod]; exact Nat.mod_eq_of_lt hj
    rw [hdiv, hmod] at e3
    obtain ⟨eL, fL⟩ := hL a ha
    obtain ⟨eLi, fLi⟩ := hL _ hAi
    obtain ⟨eUj, fUj⟩ := hU _ hBj
    obtain ⟨eU, fU⟩ := hU b hb
    rw [eL, eLi] at e1
    rw [eUj, eU] at e2
    rw [eLi, eUj] at e3
    have i1 := id2_rows p hp T K' s hK _ _ fL fLi e1 x hx hcell
    have i2 := id2_rows p hp T K' s' hK _ _ fUj fU e2 x hx hcell
    have i3 := id2_rows p hp T K' s'' hK _ _ fLi fUj e3 x hx hcell
    linarith
  · obtain ⟨s1, s2, s3, e⟩ := hVf i hi
    obtain ⟨eV, fV⟩ := hV i hi
    rw [eV] at e
    have := id3_sound p hp T K' s1 s2 s3 _ hK (validRow_rowNatQ p hp _ fV) e x hx hcell
    rwa [decRow_rowNatQ p hp _ fV] at this

end KC2

#print axioms KC2.idChain_sound
