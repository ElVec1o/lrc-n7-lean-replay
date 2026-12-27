import Mathlib
import LRSpectrumFull.Delta5.N7.WLeafQ2E

/-!
# N7.WLeafQ2F: the lane inequality behind `fkQ` (LEAN_WLEAFQ2, 2026-12-26)
-/

namespace Delta5.N7acc.Q
open Delta5.N7acc

lemma laneL_lt (p : Par) (T : ℕ) (hT : ValidT p T) (ps : List (ℕ × ℕ)) (hm : ∀ r ∈ ps, r.2 < 2 ^ p.MB)
    (hlen : ps.length < 256) : laneSum p T ps p.L < 2 ^ (p.MB + 8) := by
  unfold laneSum
  have h1 : ∀ t ∈ ps.map (fun r => r.2 * dg (2 ^ p.W) (dgT p T r.1) p.L), t ≤ 2 ^ p.MB := by
    intro t ht
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 ht
    have a1 := hm r hr
    have a2 : dg (2 ^ p.W) (dgT p T r.1) p.L ≤ 1 := by
      rcases hT r.1 with h0 | ⟨h1, _⟩
      · rw [h0]; simp [dg]
      · rw [h1]
    calc r.2 * dg (2 ^ p.W) (dgT p T r.1) p.L ≤ 2 ^ p.MB * 1 := Nat.mul_le_mul (le_of_lt a1) a2
      _ = 2 ^ p.MB := mul_one _
  have h2 := List.sum_le_card_nsmul _ _ h1
  rw [List.length_map, smul_eq_mul] at h2
  calc _ ≤ ps.length * 2 ^ p.MB := h2
    _ < 2 ^ 8 * 2 ^ p.MB := Nat.mul_lt_mul_of_pos_right (by simpa using hlen) (by positivity)
    _ = 2 ^ (p.MB + 8) := by rw [← pow_add, add_comm]

lemma onesN_pos (w n : ℕ) (hn : 1 ≤ n) : 0 < onesN w n := by
  unfold onesN
  apply Finset.sum_pos
  · intro i _; positivity
  · exact ⟨0, Finset.mem_range.2 (by omega)⟩

set_option maxHeartbeats 2000000 in
theorem core_lane (p : Par) (hp : PF p) (T : ℕ) (hT : ValidT p T) (d N G' : ℕ) (ps : List (ℕ × ℕ))
    (hd2 : d < 2 ^ p.MB) (hps : ∀ r ∈ ps, r.2 < 2 ^ p.MB) (hlen : ps.length < 256)
    (hG : G' < p.XL) (hGm : Nat.land G' p.hiG = 0) (hN : N < p.XL) (hNm : Nat.land N p.hiN = 0)
    (q : ℕ) (hq : q = (ps.map fun r => r.2 * dgT p T r.1).sum)
    (hble : p.beta * d ≤ p.beta * (Nat.mod (Nat.shiftRight q p.WL) p.B) + p.Hh)
    (V : ℕ)
    (hV : V = Nat.sub (Nat.sub (Nat.add (Nat.add (Nat.mul d G')
      (Nat.mul (Nat.sub (Nat.add (Nat.mul p.beta (Nat.mod (Nat.shiftRight q p.WL) p.B)) p.Hh) (Nat.mul p.beta d)) p.ones)) N)
      (Nat.mod q p.XL)) (Nat.mod N p.Bm1))
    (hVm : Nat.land V p.Hones = p.Hones) (hVlt : V < p.XL) :
    ∀ l < p.L, 0 ≤ (d : ℤ) * ((dg (2 ^ p.W) G' l : ℤ) - p.beta) - ((laneSum p T ps l : ℤ) - p.beta * laneSum p T ps p.L)
        + (dg (2 ^ p.W) N l : ℤ) - (if l = 0 then ((∑ j ∈ Finset.range p.L, dg (2 ^ p.W) N j : ℕ) : ℤ) else 0) := by
  have hW := hp.hW
  have hB1 := base_gt_one p.W (by omega)
  obtain ⟨hB64, hH32, hq16, hsmall⟩ := pow_facts p.W (p.MB + p.BE + 9) (by have := hp.hMB; omega)
  have hbe : p.beta = 2 ^ p.BE := hp.hbeta
  -- small products
  have hp1 : 2 ^ p.MB * 2 ^ (p.BE + 1) ≤ 2 ^ (p.W - 6) := by
    rw [← pow_add]; exact le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) hsmall
  have hp2 : 2 ^ p.BE * 2 ^ (p.MB + 8) ≤ 2 ^ (p.W - 6) := by
    rw [← pow_add]; exact le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) hsmall
  have hp3 : 2 ^ p.BE * 2 ^ p.MB ≤ 2 ^ (p.W - 6) := by
    rw [← pow_add]; exact le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) hsmall
  have hp4 : 2 ^ (p.MB + p.BE + 9) ≤ 2 ^ (p.W - 6) := hsmall
  generalize ha : 2 ^ (p.W - 6) = a at *
  -- digits of G' and N
  have hMlt : ∀ k, 2 ^ p.W - 2 ^ k < 2 ^ p.W := fun k => Nat.sub_lt (by positivity) (by positivity)
  have hGdig : ∀ l < p.L, dg (2 ^ p.W) G' l < 2 ^ (p.BE + 1) := by
    intro l hl
    exact mask_lt p.W p.L (2 ^ p.W - 2 ^ (p.BE + 1)) (p.BE + 1) (by omega) (hMlt _)
      (fun i hi hiw => testBit_pow2_sub _ _ _ hi hiw) (by have := hp.hBE; omega) G'
      (by have := hGm; rw [hp.hhiG, hp.hones] at this; exact this) l hl
  have hNdig : ∀ l < p.L, dg (2 ^ p.W) N l < a := by
    intro l hl
    have := mask_lt p.W p.L (2 ^ p.W - 2 ^ (p.W - 6)) (p.W - 6) (by omega) (hMlt _)
      (fun i hi hiw => testBit_pow2_sub _ _ _ hi hiw) (by omega) N
      (by have := hNm; rw [hp.hhiN, hp.hones] at this; exact this) l hl
    rwa [ha] at this
  -- the lanes of q
  have hSlt : ∀ l < p.L + 1, laneSum p T ps l < 2 ^ p.W := by
    intro l hl
    have := laneSum_lt p hp T hT ps hps hlen l (by omega)
    omega
  have hqexp : q = ∑ l ∈ Finset.range (p.L + 1), laneSum p T ps l * (2 ^ p.W) ^ l := by
    rw [hq]; exact q_expand p hp T ps
  have hqd : ∀ l < p.L + 1, dg (2 ^ p.W) q l = laneSum p T ps l := by
    intro l hl; rw [hqexp]; exact dg_of_sum hB1 (p.L + 1) _ hSlt l hl
  have hs : Nat.mod (Nat.shiftRight q p.WL) p.B = laneSum p T ps p.L := by
    rw [← hqd p.L (by omega), shr_eq]
    show q / 2 ^ p.WL % p.B = _
    rw [hp.hWL, hp.hB, pow_mul]; rfl
  have hQt : Nat.mod q p.XL = ∑ l ∈ Finset.range p.L, laneSum p T ps l * (2 ^ p.W) ^ l := by
    have hlow : ∑ l ∈ Finset.range p.L, laneSum p T ps l * (2 ^ p.W) ^ l < (2 ^ p.W) ^ p.L :=
      kron_lt hB1 p.L _ (fun l hl => hSlt l (by omega))
    show q % p.XL = _
    rw [hqexp, Finset.sum_range_succ, hp.hXL, Nat.add_mul_mod_self_right]
    exact Nat.mod_eq_of_lt hlow
  have hNsum : N = ∑ l ∈ Finset.range p.L, dg (2 ^ p.W) N l * (2 ^ p.W) ^ l :=
    sum_dg hB1 p.L N (by rw [← hp.hXL]; exact hN)
  have hGsum : G' = ∑ l ∈ Finset.range p.L, dg (2 ^ p.W) G' l * (2 ^ p.W) ^ l :=
    sum_dg hB1 p.L G' (by rw [← hp.hXL]; exact hG)
  have hsig : ∑ l ∈ Finset.range p.L, dg (2 ^ p.W) N l ≤ 16 * a := by
    calc _ ≤ ∑ l ∈ Finset.range p.L, a := Finset.sum_le_sum (fun l hl => le_of_lt (hNdig l (Finset.mem_range.1 hl)))
      _ = p.L * a := by simp
      _ ≤ 16 * a := Nat.mul_le_mul_right _ hp.hL16
  have hsg : Nat.mod N p.Bm1 = ∑ l ∈ Finset.range p.L, dg (2 ^ p.W) N l := by
    rw [hp.hBm1]
    show N % (2 ^ p.W - 1) = _
    have hk : (∑ l ∈ Finset.range p.L, dg (2 ^ p.W) N l * (2 ^ p.W) ^ l) % (2 ^ p.W - 1) =
        (∑ l ∈ Finset.range p.L, dg (2 ^ p.W) N l) % (2 ^ p.W - 1) := kron_mod hB1 p.L (fun l => dg (2 ^ p.W) N l)
    rw [← hNsum] at hk
    rw [hk]; exact Nat.mod_eq_of_lt (by omega)
  rw [hs] at hV hble
  have hsL : laneSum p T ps p.L < 2 ^ (p.MB + 8) := laneL_lt p T hT ps hps hlen
  generalize hsdef : laneSum p T ps p.L = s at hV hble hsL ⊢
  generalize hcc : Nat.sub (Nat.add (Nat.mul p.beta s) p.Hh) (Nat.mul p.beta d) = cc at hV
  have hHh : p.Hh = 32 * a := by rw [hp.hHh, hH32]
  have hccZ : (cc : ℤ) = (p.beta : ℤ) * s + 32 * a - p.beta * d := by
    rw [← hcc]
    simp only [Nat.sub_eq, Nat.add_eq, Nat.mul_eq]
    rw [hHh] at hble ⊢
    rw [Nat.cast_sub hble]; push_cast; ring
  rw [hQt, hsg] at hV
  have hVne : V ≠ 0 := by
    intro h0
    rw [h0] at hVm
    have h1 : 0 < p.Hones := by
      rw [hp.hHones, hp.hones]; exact Nat.mul_pos (by positivity) (onesN_pos _ _ hp.hL1)
    have h2 : Nat.land 0 p.Hones = 0 := Nat.zero_and _
    omega
  simp only [Nat.sub_eq, Nat.add_eq, Nat.mul_eq] at hV
  generalize hQn : ∑ l ∈ Finset.range p.L, laneSum p T ps l * (2 ^ p.W) ^ l = Qn at hV
  generalize hσn : ∑ l ∈ Finset.range p.L, dg (2 ^ p.W) N l = σn at hV hsig ⊢
  have hVc : (V : ℤ) = (d : ℤ) * G' + (cc : ℤ) * p.ones + N - Qn - σn := by
    have : ((d * G' + cc * p.ones + N : ℕ) : ℤ) = (d : ℤ) * G' + (cc : ℤ) * p.ones + N := by push_cast; ring
    rw [← this]
    omega
  obtain ⟨Bz, hBz⟩ : ∃ Bz : ℤ, Bz = ((2 ^ p.W : ℕ) : ℤ) := ⟨_, rfl⟩
  have hcp : ∀ l : ℕ, (((2 ^ p.W) ^ l : ℕ) : ℤ) = Bz ^ l := by intro l; rw [Nat.cast_pow, hBz]
  have hGz : (G' : ℤ) = ∑ l ∈ Finset.range p.L, (dg (2 ^ p.W) G' l : ℤ) * Bz ^ l := by
    have := congrArg (Nat.cast : ℕ → ℤ) hGsum
    rw [Nat.cast_sum] at this; simpa only [Nat.cast_mul, hcp] using this
  have hNz : (N : ℤ) = ∑ l ∈ Finset.range p.L, (dg (2 ^ p.W) N l : ℤ) * Bz ^ l := by
    have := congrArg (Nat.cast : ℕ → ℤ) hNsum
    rw [Nat.cast_sum] at this; simpa only [Nat.cast_mul, hcp] using this
  have hQz : (Qn : ℤ) = ∑ l ∈ Finset.range p.L, (laneSum p T ps l : ℤ) * Bz ^ l := by
    have := congrArg (Nat.cast : ℕ → ℤ) hQn
    rw [Nat.cast_sum] at this; simp only [Nat.cast_mul, hcp] at this; exact this.symm
  have honesz : (p.ones : ℤ) = ∑ l ∈ Finset.range p.L, Bz ^ l := by
    rw [hp.hones]; unfold onesN; rw [Nat.cast_sum]; exact Finset.sum_congr rfl (fun l _ => hcp l)
  obtain ⟨u, hu⟩ : ∃ u : ℕ → ℤ, ∀ l, u l = (d : ℤ) * (dg (2 ^ p.W) G' l : ℤ) + (cc : ℤ) + (dg (2 ^ p.W) N l : ℤ)
      - (laneSum p T ps l : ℤ) - (if l = 0 then (σn : ℤ) else 0) := ⟨_, fun _ => rfl⟩
  have hite : ∑ l ∈ Finset.range p.L, (if l = 0 then (σn : ℤ) else 0) * Bz ^ l = σn := by
    rw [Finset.sum_eq_single 0]
    · simp
    · intro b _ hb; simp [hb]
    · intro h; exact absurd (Finset.mem_range.2 (by have := hp.hL1; omega)) h
  have hrhs : ∑ l ∈ Finset.range p.L, u l * Bz ^ l = (d : ℤ) * ∑ l ∈ Finset.range p.L, (dg (2 ^ p.W) G' l : ℤ) * Bz ^ l
      + (cc : ℤ) * ∑ l ∈ Finset.range p.L, Bz ^ l + ∑ l ∈ Finset.range p.L, (dg (2 ^ p.W) N l : ℤ) * Bz ^ l
      - ∑ l ∈ Finset.range p.L, (laneSum p T ps l : ℤ) * Bz ^ l - σn := by
    have e : ∀ l, u l * Bz ^ l = (d : ℤ) * ((dg (2 ^ p.W) G' l : ℤ) * Bz ^ l) + (cc : ℤ) * Bz ^ l
        + (dg (2 ^ p.W) N l : ℤ) * Bz ^ l - (laneSum p T ps l : ℤ) * Bz ^ l - (if l = 0 then (σn : ℤ) else 0) * Bz ^ l := by
      intro l; rw [hu l]; ring
    simp only [e]
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, hite,
      ← Finset.mul_sum, ← Finset.mul_sum]
  have hVsum : (V : ℤ) = ∑ l ∈ Finset.range p.L, u l * ((2 ^ p.W : ℕ) : ℤ) ^ l := by
    rw [← hBz, hrhs, ← hGz, ← hNz, ← hQz, ← honesz]; exact hVc
  -- bounds
  have hbnd : ∀ l < p.L, 0 ≤ u l ∧ u l < ((2 ^ p.W : ℕ) : ℤ) := by
    intro l hl
    have hx1 : d * dg (2 ^ p.W) G' l ≤ a :=
      le_trans (Nat.mul_le_mul hd2.le (hGdig l hl).le) hp1
    have hx2 : p.beta * s ≤ a := by
      rw [hbe]; exact le_trans (Nat.mul_le_mul le_rfl hsL.le) hp2
    have hx3 : p.beta * d ≤ a := by
      rw [hbe]; exact le_trans (Nat.mul_le_mul le_rfl hd2.le) hp3
    have hx4 : laneSum p T ps l ≤ a :=
      le_trans (laneSum_lt p hp T hT ps hps hlen l (by omega)).le hp4
    have hz : (if l = 0 then σn else 0) = 0 ∨ (if l = 0 then σn else 0) = σn := by split_ifs <;> simp
    have := u_bounds a (d * dg (2 ^ p.W) G' l) (p.beta * s) (p.beta * d) (laneSum p T ps l)
      (dg (2 ^ p.W) N l) σn (by omega) hsig hx1 hx2 hx3 hx4 (hNdig l hl).le (if l = 0 then σn else 0) hz
    have hcz : (((if l = 0 then σn else 0 : ℕ)) : ℤ) = if l = 0 then (σn : ℤ) else 0 := by split_ifs <;> simp
    rw [hcz] at this
    push_cast at this
    have hB : ((2 ^ p.W : ℕ) : ℤ) = 64 * a := by rw [hB64]; push_cast; ring
    rw [hu l, hccZ, hB]
    constructor <;> linarith [this.1, this.2]
  have hVlt' : V < (2 ^ p.W) ^ p.L := by rw [← hp.hXL]; exact hVlt
  have hVm' : V &&& (onesN p.W p.L * 2 ^ (p.W - 1)) = onesN p.W p.L * 2 ^ (p.W - 1) := by
    have := hVm
    rw [hp.hHones, hp.hones, mul_comm] at this
    exact this
  have hlane := lane_ge p.W p.L (by omega) V u hVsum (fun l hl => (hbnd l hl).1) (fun l hl => (hbnd l hl).2) hVlt' hVm'
  intro l hl
  have h1 := hlane l hl
  have hH : (((2 ^ (p.W - 1) : ℕ)) : ℤ) = 32 * a := by rw [hH32]; push_cast; ring
  rw [hH, hu l, hccZ] at h1
  split_ifs at h1 ⊢ <;> nlinarith [h1]

end Delta5.N7acc.Q
