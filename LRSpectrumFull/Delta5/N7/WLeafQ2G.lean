import Mathlib
import LRSpectrumFull.Delta5.N7.WLeafQ2F

/-!
# N7.WLeafQ2G: from the lane inequality to `fkOK` (LEAN_WLEAFQ2, 2026-12-26)
-/

namespace Delta5.N7acc.Q
open Delta5.N7acc

lemma sum_lane (p : Par) (T l : ℕ) : ∀ ps : List (ℕ × ℕ),
    (ps.map fun r => (r.2 : ℤ) * ((dg (2 ^ p.W) (dgT p T r.1) l : ℤ) - p.beta * (dg (2 ^ p.W) (dgT p T r.1) p.L : ℤ))).sum
      = (laneSum p T ps l : ℤ) - p.beta * (laneSum p T ps p.L : ℤ) := by
  intro ps
  induction ps with
  | nil => simp [laneSum]
  | cons r rs ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    unfold laneSum
    simp only [List.map_cons, List.sum_cons]
    push_cast
    ring

lemma cf_rowAt (p : Par) (T : ℕ) (hT : ValidT p T) (i l : ℕ) (hl : l < p.L) :
    cf (rowAt p T i) l = (dg (2 ^ p.W) (dgT p T i) l : ℤ) - p.beta * (dg (2 ^ p.W) (dgT p T i) p.L : ℤ) := by
  unfold rowAt
  split_ifs with he
  · rw [cf_decRow p _ l hl, he]; simp
  · rcases hT i with h0 | ⟨h1, _⟩
    · rw [h0]; simp [cf_nil, dg]
    · exact absurd h1 he

theorem lane_to_fkOK (p : Par) (hp : PF p) (T : ℕ) (hT : ValidT p T) (d N G' : ℕ) (ps : List (ℕ × ℕ))
    (hd0 : 0 < d) (hps : ∀ r ∈ ps, r.1 < p.IM)
    (hlane : ∀ l < p.L, 0 ≤ (d : ℤ) * ((dg (2 ^ p.W) G' l : ℤ) - p.beta) - ((laneSum p T ps l : ℤ) - p.beta * laneSum p T ps p.L)
        + (dg (2 ^ p.W) N l : ℤ) - (if l = 0 then ((∑ j ∈ Finset.range p.L, dg (2 ^ p.W) N j : ℕ) : ℤ) else 0)) :
    fkOK (p.L - 1) ((List.range p.IM).map (rowAt p T)) (decRow p G') (d : ℤ) (ps.map fun r => (r.1, (r.2 : ℤ))) = true := by
  have hcomb : ∀ l < p.L, comb ((List.range p.IM).map (rowAt p T)) (ps.map fun r => (r.1, (r.2 : ℤ))) l
      = (laneSum p T ps l : ℤ) - p.beta * laneSum p T ps p.L := by
    intro l hl
    unfold comb
    rw [List.map_map]
    have hterm : ∀ r ∈ ps, ((fun q : ℕ × ℤ => q.2 * cf (((List.range p.IM).map (rowAt p T)).getD q.1 []) l) ∘
        fun r : ℕ × ℕ => (r.1, (r.2 : ℤ))) r
        = (r.2 : ℤ) * ((dg (2 ^ p.W) (dgT p T r.1) l : ℤ) - p.beta * (dg (2 ^ p.W) (dgT p T r.1) p.L : ℤ)) := by
      intro r hr
      simp only [Function.comp]
      have hi := hps r hr
      have : ((List.range p.IM).map (rowAt p T)).getD r.1 [] = rowAt p T r.1 := by
        rw [List.getD_eq_getElem _ _ (by simp [hi])]; simp
      rw [this, cf_rowAt p T hT r.1 l hl]
    rw [List.map_congr_left hterm]
    exact sum_lane p T l ps
  unfold fkOK
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨by exact_mod_cast hd0, ?_⟩, ?_⟩
  · intro q hq
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hq
    refine ⟨by simp, ?_⟩
    simpa using hps r hr
  · have hL1 := hp.hL1
    obtain ⟨nv, hnv⟩ : ∃ nv, p.L = nv + 1 := ⟨p.L - 1, by omega⟩
    have hnv' : p.L - 1 = nv := by omega
    rw [hnv']
    have hE : ∀ l < p.L, (d : ℤ) * cf (decRow p G') l - comb ((List.range p.IM).map (rowAt p T)) (ps.map fun r => (r.1, (r.2 : ℤ))) l
        = (d : ℤ) * ((dg (2 ^ p.W) G' l : ℤ) - p.beta) - ((laneSum p T ps l : ℤ) - p.beta * laneSum p T ps p.L) := by
      intro l hl; rw [cf_decRow p _ l hl, hcomb l hl]
    set E : ℕ → ℤ := fun l => (d : ℤ) * cf (decRow p G') l - comb ((List.range p.IM).map (rowAt p T)) (ps.map fun r => (r.1, (r.2 : ℤ))) l with hEdef
    have h0 := hlane 0 (by omega)
    have hv : ∀ v < nv, 0 ≤ E (v + 1) + (dg (2 ^ p.W) N (v + 1) : ℤ) := by
      intro v hv
      have := hlane (v + 1) (by omega)
      simp only [Nat.succ_ne_zero, if_false, sub_zero] at this
      have e := hE (v + 1) (by omega)
      show 0 ≤ (d : ℤ) * cf (decRow p G') (v + 1) - _ + _
      rw [e]; linarith
    have hsig : (((∑ j ∈ Finset.range p.L, dg (2 ^ p.W) N j : ℕ)) : ℤ)
        = (dg (2 ^ p.W) N 0 : ℤ) + ∑ v ∈ Finset.range nv, (dg (2 ^ p.W) N (v + 1) : ℤ) := by
      rw [hnv, Finset.sum_range_succ']; push_cast; ring
    simp only [if_true] at h0
    rw [hsig] at h0
    have e0 := hE 0 (by omega)
    have hmin : ∀ v ∈ Finset.range nv, -((dg (2 ^ p.W) N (v + 1) : ℕ) : ℤ) ≤ min (E (v + 1)) 0 := by
      intro v hv'
      have := hv v (Finset.mem_range.1 hv')
      apply le_min <;> linarith
    have hsum := Finset.sum_le_sum hmin
    rw [Finset.sum_neg_distrib] at hsum
    show 0 ≤ E 0 + ∑ v ∈ Finset.range nv, min (E (v + 1)) 0
    have : E 0 = (d : ℤ) * ((dg (2 ^ p.W) G' 0 : ℤ) - p.beta) - ((laneSum p T ps 0 : ℤ) - p.beta * laneSum p T ps p.L) := e0
    rw [this]
    linarith

end Delta5.N7acc.Q
