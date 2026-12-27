import Mathlib
import LRSpectrumFull.Delta5.N7.WLeafQS

/-!
# N7.WLeafQ2A: parameter facts for the fact-per-Nat checker (LEAN_WLEAFQ2, 2026-12-26)

`PF p`: the parameter record `p` is the one built by `mkPar` from `parOK` parameters.  Mathlib + WLeafQ/WLeafQS only.
-/

namespace Delta5.N7acc.Q

structure PF (p : Par) : Prop where
  hW : 16 ≤ p.W
  hL1 : 1 ≤ p.L
  hL16 : p.L ≤ 16
  hMB : p.MB + p.BE + 16 ≤ p.W
  hBE : p.BE + 18 ≤ p.W
  hIB : 1 ≤ p.IB
  hB : p.B = 2 ^ p.W
  hXL : p.XL = (2 ^ p.W) ^ p.L
  hWL : p.WL = p.W * p.L
  hRS : p.RS = p.W * (p.L + 1)
  hX : p.X = (2 ^ p.W) ^ (p.L + 1)
  hones : p.ones = onesN p.W p.L
  hbeta : p.beta = 2 ^ p.BE
  hbones : p.bones = p.beta * p.ones
  hb2ones : p.b2ones = 2 * p.beta * p.ones
  hhiG : p.hiG = p.ones * (2 ^ p.W - 2 ^ (p.BE + 1))
  hhiN : p.hiN = p.ones * (2 ^ p.W - 2 ^ (p.W - 6))
  hHh : p.Hh = 2 ^ (p.W - 1)
  hHones : p.Hones = 2 ^ (p.W - 1) * p.ones
  hBm1 : p.Bm1 = 2 ^ p.W - 1
  hDM : p.DM = 2 ^ p.MB
  hPB : p.PB = p.IB + p.MB
  hPM : p.PM = 2 ^ (p.IB + p.MB)
  hIM : p.IM = 2 ^ p.IB
  hemp : p.emp = p.beta * p.ones - 1

theorem pf_mk (W L BE MB IB : ℕ) (hok : parOK (mkPar W L BE MB IB) = true) : PF (mkPar W L BE MB IB) := by
  simp only [parOK, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := hok
  have hW : 16 ≤ W := h1
  have hL1 : 1 ≤ L := h2
  have hones : (2 ^ (W * L) - 1) / (2 ^ W - 1) = onesN W L := by
    rw [onesN_eq W L (by omega), pow_mul]
  exact
  { hW := hW, hL1 := hL1, hL16 := h3, hMB := h4, hBE := h5, hIB := h6
    hB := rfl, hXL := by simp only [mkPar]; rw [pow_mul], hWL := rfl, hRS := rfl
    hX := by simp only [mkPar]; rw [pow_mul], hones := hones, hbeta := rfl, hbones := rfl
    hb2ones := rfl, hhiG := rfl, hhiN := rfl, hHh := rfl, hHones := rfl, hBm1 := rfl
    hDM := rfl, hPB := rfl, hPM := rfl, hIM := rfl, hemp := rfl }

end Delta5.N7acc.Q
