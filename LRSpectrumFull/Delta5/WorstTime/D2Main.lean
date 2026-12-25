import LRSpectrumFull.Delta5.WorstTime.Run

namespace Delta5.WorstTime.D2Main
open Zone

def pr : Params := { d := 2, D := 4, P := 1, rounds := 1, hn := 3, hd := 4, reg := [⟨0, 1, 1, 1⟩, ⟨1, 0, 3, 1⟩, ⟨1, 2, 1, 1⟩, ⟨2, 1, 6, 1⟩] }

def cert : List ℕ := [1, 0, 0, 1, 3, 0, 2, 1, 2, 2, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 1, 2, 0, 1, 0, 1, 2, 1, 1, 2, 1, 0, 1, 1, 0, 1, 0, 0, 2, 2, 1, 2, 2, 0, 1, 0, 1, 3, 0, 1, 0, 1, 7, 1, 1, 2, 1, 0, 1, 5, 0]

theorem pr_ok : pr.Ok := by unfold Params.Ok pr; decide

theorem cert_ok : check pr 1000 cert = true := by decide +kernel

end Delta5.WorstTime.D2Main
