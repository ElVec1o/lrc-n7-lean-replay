import Mathlib
import LRSpectrumFull.Delta5.N7.WLeafQ2G

/-!
# N7.WLeafQ2H: soundness of the fact-per-Nat check `fkQ` (LEAN_WLEAFQ2, 2026-12-26)
-/

namespace Delta5.N7acc.Q
open Delta5.N7acc

lemma evalRow_nil (nv : ℕ) (x : ℕ → ℝ) : evalRow nv [] x = 0 := by
  unfold evalRow lin; simp [cf_nil]

lemma cell_rows (p : Par) (T : ℕ) (x : ℕ → ℝ) (hc : CellT p T x) :
    ∀ r ∈ (List.range p.IM).map (rowAt p T), 0 ≤ evalRow (p.L - 1) r x := by
  intro r hr
  obtain ⟨i, _, rfl⟩ := List.mem_map.1 hr
  unfold rowAt
  split_ifs with he
  · exact hc i he
  · rw [evalRow_nil]

/-- the packed `-1`: digits of `emp` -/
lemma dg_emp (p : Par) (hp : PF p) : ∀ l < p.L, dg (2 ^ p.W) p.emp l = if l = 0 then p.beta - 1 else p.beta := by
  have hB1 := base_gt_one p.W (by have := hp.hW; omega)
  have hbe : 1 ≤ p.beta := by rw [hp.hbeta]; exact Nat.one_le_two_pow
  have hbeB : p.beta < 2 ^ p.W := by
    rw [hp.hbeta]; exact Nat.pow_lt_pow_right (by norm_num) (by have := hp.hBE; omega)
  have hsum : p.emp = ∑ l ∈ Finset.range p.L, (if l = 0 then p.beta - 1 else p.beta) * (2 ^ p.W) ^ l := by
    have h1 : p.beta * p.ones = (∑ l ∈ Finset.range p.L, (if l = 0 then p.beta - 1 else p.beta) * (2 ^ p.W) ^ l) + 1 := by
      rw [hp.hones]
      unfold onesN
      rw [Finset.mul_sum]
      have : ∀ l ∈ Finset.range p.L, p.beta * (2 ^ p.W) ^ l =
          (if l = 0 then p.beta - 1 else p.beta) * (2 ^ p.W) ^ l + (if l = 0 then 1 else 0) := by
        intro l _
        by_cases h0 : l = 0
        · subst h0; simp; omega
        · simp [h0]
      rw [Finset.sum_congr rfl this, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_eq_single 0]
      · simp
      · intro b _ hb; simp [hb]
      · intro h; exact absurd (Finset.mem_range.2 (by have := hp.hL1; omega)) h
    rw [hp.hemp]; omega
  intro l hl
  rw [hsum]
  exact dg_of_sum hB1 p.L _ (fun l _ => by split_ifs <;> omega) l hl

lemma eval_emp (p : Par) (hp : PF p) (x : ℕ → ℝ) : evalRow (p.L - 1) (decRow p p.emp) x = -1 := by
  have hL1 := hp.hL1
  have h0 : cf (decRow p p.emp) 0 = -1 := by
    rw [cf_decRow p _ 0 (by omega), dg_emp p hp 0 (by omega)]
    have : 1 ≤ p.beta := by rw [hp.hbeta]; exact Nat.one_le_two_pow
    simp; omega
  have hv : ∀ v < p.L - 1, cf (decRow p p.emp) (v + 1) = 0 := by
    intro v hv
    rw [cf_decRow p _ (v + 1) (by omega), dg_emp p hp (v + 1) (by omega)]
    simp
  unfold evalRow lin
  rw [h0, Finset.sum_eq_zero]
  · simp
  · intro v hv'
    rw [hv v (Finset.mem_range.1 hv')]; simp

set_option maxHeartbeats 1000000 in
theorem fkQ_sound (p : Par) (hp : PF p) (T G F : ℕ) (hT : ValidT p T) (h : fkQ p T G F = true) :
    ∀ x, Box x → CellT p T x → 0 ≤ evalRow (p.L - 1) (decRow p G) x := by
  unfold fkQ at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq, Nat.blt_eq, Nat.ble_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hc, hd0⟩, hG1⟩, hGm⟩, hNm⟩, hble⟩, hVm⟩, hVlt⟩ := h
  generalize hF1 : Nat.shiftRight F 2 = F1 at *
  generalize hd : Nat.mod F1 p.DM = d at *
  generalize hF2 : Nat.shiftRight F1 p.MB = F2 at *
  generalize hnn : Nat.mod F2 256 = nn at *
  generalize hF3 : Nat.shiftRight F2 8 = F3 at *
  generalize hN : Nat.mod F3 p.XL = N at *
  generalize hF4 : Nat.shiftRight F3 p.WL = F4 at *
  have hq : pairLoopQ p T nn F4 = ((prs p nn F4).map fun r => r.2 * dgT p T r.1).sum := by
    rw [pairLoopQ_eq, plq_eq, zero_add]
    congr 1
    apply List.map_congr_left
    intro r _
    rw [shr_mod_eq_dgT p hp]
  generalize hqq : pairLoopQ p T nn F4 = q at *
  generalize hGdef : (if Nat.mod F 4 = 1 then G else p.emp) = G' at *
  have hdlt : d < 2 ^ p.MB := by rw [← hd, ← hp.hDM]; exact Nat.mod_lt _ (by rw [hp.hDM]; positivity)
  have hnnlt : nn < 256 := by rw [← hnn]; exact Nat.mod_lt _ (by norm_num)
  have hNlt : N < p.XL := by rw [← hN]; exact Nat.mod_lt _ (by rw [hp.hXL]; positivity)
  have hd0' : 0 < d := hd0
  have hps := prs_mem p hp nn F4
  have hlane := core_lane p hp T hT d N G' (prs p nn F4) hdlt (fun r hr => (hps r hr).2)
    (by rw [length_prs]; exact hnnlt) hG1 hGm hNlt hNm q hq hble _ rfl hVm hVlt
  have hfk := lane_to_fkOK p hp T hT d N G' (prs p nn F4) hd0' (fun r hr => (hps r hr).1) hlane
  intro x hx hcell
  have hmain := fkOK_sound _ _ _ _ _ hfk x hx (cell_rows p T x hcell)
  rcases hc with h1 | h2
  · rw [if_pos h1] at hGdef
    rw [← hGdef] at hmain; exact hmain
  · have hne : ¬ (Nat.mod F 4 = 1) := by omega
    rw [if_neg hne] at hGdef
    rw [← hGdef, eval_emp p hp] at hmain
    exact absurd hmain (by norm_num)

end Delta5.N7acc.Q

#print axioms Delta5.N7acc.Q.fkQ_sound
