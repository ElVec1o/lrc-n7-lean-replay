import Mathlib
import LRSpectrumFull.Delta5.N7.KC2.Defs
import LRSpectrumFull.Delta5.N7.WLeafRD2

/-!
# N7.KC2.Compat: the KC2 parameter record against the production record `Q.Par` (KC2_IMPL, 2027-01-02)

`KC2.Par` (Defs) stores derived constants as fields; `Compat kp p` says every field that the KC2 checker reads equals the
corresponding value of the production record `p : Delta5.N7acc.Q.Par` (used by all production soundness lemmas).
`compat_PAR` discharges it for the concrete `PAR` against `Q.mkPar 88 13 12 54 7`.
-/

namespace KC2
open Delta5.N7acc Delta5.N7acc.Q

structure Compat (kp : KC2.Par) (p : Q.Par) : Prop where
  hW : kp.W = p.W
  hRS : kp.RS = p.RS
  hX : kp.X = p.X
  hXm1 : kp.Xm1 = p.X - 1
  hXL : kp.XL = p.XL
  hWL : kp.WL = p.WL
  hB : kp.B = p.B
  hbeta : kp.beta = p.beta
  hones : kp.ones = p.ones
  hb2ones : kp.b2ones = p.b2ones
  hhiG : kp.hiG = p.hiG
  hhiN : kp.hiN = p.hiN
  hHh : kp.Hh = p.Hh
  hHones : kp.Hones = p.Hones
  hBm1 : kp.Bm1 = p.Bm1
  hDM : kp.DM = p.DM
  hPB : kp.PB = p.PB
  hPM : kp.PM = p.PM
  hIB : kp.IB = p.IB
  hIM : kp.IM = p.IM
  hZ : kp.Z = p.bones + p.XL
  hS0 : kp.S0 = 35 + p.WL
  hS1 : kp.S1 = 2 + p.MB
  hS2 : kp.S2 = 2 + p.MB + 8 + p.WL
  hS3 : kp.S3 = 2 + p.MB + 8

theorem compat_PAR : Compat PAR (Q.mkPar 88 13 12 54 7) := by
  unfold PAR mkPar Q.mkPar
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    decide +kernel

end KC2

#print axioms KC2.compat_PAR
