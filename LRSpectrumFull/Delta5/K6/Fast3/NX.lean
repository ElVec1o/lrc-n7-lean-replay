import LRSpectrumFull.Delta5.K6.Fast3.NT
import LRSpectrumFull.Delta5.K6.Bridge.LeavesX

/-!
# Delta5.K6.Fast3.NX: integer leaves F (sharp constants, levels 3..6), C and R (LEAN_K6LEAVES2, 2026-12-26)

Integer ports (coordinates `x / SC`, `SC = 2^100`) of `Bridge.fCheckX`, `Bridge.cCheck`, `Bridge.rCheck`; each integer
test implies the rational one on `toK s`, so soundness is that of `Bridge.fCheckX_sound`, `cCheck_sound`,
`rCheck_sound` (which rest on `freeF3`, `freeF4` and `lapGood`).  Nothing is assumed.

* `fCheckNS`: rule F at levels `a = 3..6` with the sharp constants `0, 2/9, 4/9, 44/63, 102/63`
  (`63 * need = 0, 14, 28, 44, 102`).  It accepts every leaf the old `Fast.fCheckN` accepts (the new constants are
  smaller), so `fLeafNS` can take the place of tag 7.
* `cCheckN` (payload `[mm]`), `rCheckN` (payload `[tn, td]`).
-/

open CoveringAtInfinity Delta5.Plan.All Delta5.K6 Delta5.K6.Fast Delta5.K6.Fast2 Delta5.K6.Bridge

namespace Delta5.K6.Fast3

def fNeedS63 : ℕ → ℕ
  | 0 => 0
  | 1 => 14
  | 2 => 28
  | 3 => 44
  | 4 => 102
  | _ => 63000

lemma fNeedS_eq63 (m : ℕ) (hm : m ≤ 4) : fNeedS m = (fNeedS63 m : ℚ) / 63 := by
  interval_cases m <;> norm_num [fNeedS, fNeedS63]

def fCheckNS (bs : List (ℕ × ℕ)) (b : NBase) (a1 b1 c1 d1 : ℕ) : Bool :=
  decide (3 ≤ bs.length) && decide (bs.length ≤ 6) && winOKN bs a1 b1 c1 d1 &&
    (match baseLoN b with
     | some c => decide (0 < cc0N bs c) &&
         decide (fNeedS63 (7 - bs.length) * SC * b1 * d1 ≤ 63 * cc0N bs c * (c1 * b1 - a1 * d1))
     | none => false)

theorem fCheckNS_imp (bs : List (ℕ × ℕ)) (b : NBase) (a1 b1 c1 d1 : ℕ) (h : fCheckNS bs b a1 b1 c1 d1 = true) :
    fCheckX (bs.map bq) (toBase b) ((a1 : ℚ) / b1) ((c1 : ℚ) / d1) = true := by
  simp only [fCheckNS, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h3, h6⟩, hwin⟩, hm⟩ := h
  obtain ⟨hb1, hd1, hle⟩ := winOKN_le hwin
  have hb1q : (0 : ℚ) < b1 := by exact_mod_cast hb1
  have hd1q : (0 : ℚ) < d1 := by exact_mod_cast hd1
  simp only [fCheckX, Bool.and_eq_true, decide_eq_true_eq, List.length_map, baseLo_toBase]
  refine ⟨⟨⟨h3, h6⟩, winOKN_imp hwin⟩, ?_⟩
  cases hb : baseLoN b with
  | none => rw [hb] at hm; simp at hm
  | some c =>
    rw [hb] at hm
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
    obtain ⟨hpos, hlen⟩ := hm
    simp only [Option.map_some, cc0_map, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨tq_pos hpos, ?_⟩
    have hsub : (c1 : ℚ) / d1 - (a1 : ℚ) / b1 = ((c1 * b1 - a1 * d1 : ℕ) : ℚ) / ((b1 * d1 : ℕ) : ℚ) := by
      rw [Nat.cast_sub hle]; push_cast; field_simp
    rw [hsub, fNeedS_eq63 _ (by omega)]
    unfold tq
    rw [div_mul_div_comm, div_le_div_iff₀ (by norm_num) (by have := SC_posQ; push_cast; positivity)]
    have hlenq : ((fNeedS63 (7 - bs.length) : ℕ) : ℚ) * SC * b1 * d1
        ≤ 63 * (cc0N bs c : ℚ) * ((c1 * b1 - a1 * d1 : ℕ) : ℚ) := by exact_mod_cast hlen
    push_cast at hlenq ⊢
    linarith

def fCheckKNS : NSt → ℕ → Bool
  | .node bs b, pl =>
    match decList 8 pl with
    | a :: b' :: c :: d :: _ => fCheckNS bs b a b' c d
    | _ => false
  | _, _ => false

theorem fCheckKNS_imp (s : NSt) (pl : ℕ) (h : fCheckKNS s pl = true) : fCheckKX (toK s) pl = true := by
  cases s with
  | gch _ _ _ _ => simp [fCheckKNS] at h
  | node bs b =>
    simp only [fCheckKNS] at h
    simp only [toK, fCheckKX]
    rcases hd : decList 8 pl with _ | ⟨a, _ | ⟨b', _ | ⟨c, _ | ⟨d, l⟩⟩⟩⟩
    · rw [hd] at h; simp at h
    · rw [hd] at h; simp at h
    · rw [hd] at h; simp at h
    · rw [hd] at h; simp at h
    · rw [hd] at h
      simp only at h ⊢
      exact fCheckNS_imp bs b a b' c d h

def fLeafNS : Leaf nFrame where
  check := fCheckKNS
  sound := fun s pl h => fLeafX.sound (toK s) pl (fCheckKNS_imp s pl h)

/-! ## C -/

def cCheckN (bs : List (ℕ × ℕ)) (b : NBase) (mm : ℕ) : Bool :=
  decide (3 ≤ bs.length) && decide (bs.length ≤ 6) &&
    (match b with
     | .bd c0 c1 => decide (0 < cc0N bs c0) &&
         winOKN bs ((9 * mm + 1) * SC) (9 * c1) ((9 * mm + 8) * SC) (9 * cc0N bs c0)
     | _ => false)

theorem cCheckN_imp (bs : List (ℕ × ℕ)) (b : NBase) (mm : ℕ) (h : cCheckN bs b mm = true) :
    cCheck (bs.map bq) (toBase b) mm = true := by
  cases b with
  | no => simp [cCheckN] at h
  | ub _ => simp [cCheckN] at h
  | bd c0 c1 =>
    simp only [cCheckN, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨h3, h6⟩, hc0, hw⟩ := h
    obtain ⟨hb1, hd1, -⟩ := winOKN_le hw
    have hwi := winOKN_imp hw
    have hS := SC_posQ
    have hc1 : (c1 : ℚ) ≠ 0 := by
      have : 0 < c1 := by omega
      exact_mod_cast this.ne'
    have hcc : (cc0N bs c0 : ℚ) ≠ 0 := by
      exact_mod_cast hc0.ne'
    simp only [cCheck, toBase, Bool.and_eq_true, decide_eq_true_eq, List.length_map, cc0_map]
    refine ⟨⟨h3, h6⟩, tq_pos hc0, ?_⟩
    have e1 : (9 * (mm : ℚ) + 1) / (9 * tq c1) = (((9 * mm + 1) * SC : ℕ) : ℚ) / ((9 * c1 : ℕ) : ℚ) := by
      unfold tq; push_cast; field_simp
    have e2 : (9 * (mm : ℚ) + 8) / (9 * tq (cc0N bs c0)) =
        (((9 * mm + 8) * SC : ℕ) : ℚ) / ((9 * cc0N bs c0 : ℕ) : ℚ) := by
      unfold tq; push_cast; field_simp
    rw [e1, e2]
    exact hwi

def cCheckKN : NSt → ℕ → Bool
  | .node bs b, pl =>
    match decList 8 pl with
    | mm :: _ => cCheckN bs b mm
    | _ => false
  | _, _ => false

theorem cCheckKN_imp (s : NSt) (pl : ℕ) (h : cCheckKN s pl = true) : cCheckK (toK s) pl = true := by
  cases s with
  | gch _ _ _ _ => simp [cCheckKN] at h
  | node bs b =>
    simp only [cCheckKN] at h
    simp only [toK, cCheckK]
    rcases hd : decList 8 pl with _ | ⟨mm, l⟩
    · rw [hd] at h; simp at h
    · rw [hd] at h
      simp only at h ⊢
      exact cCheckN_imp bs b mm h

def cLeafN : Leaf nFrame where
  check := cCheckKN
  sound := fun s pl h => cLeaf.sound (toK s) pl (cCheckKN_imp s pl h)

/-! ## R -/

def rCheckN (bs : List (ℕ × ℕ)) (b : NBase) (tn td : ℕ) : Bool :=
  decide (3 ≤ bs.length) && decide (bs.length ≤ 6) &&
    (match b with
     | .ub c0 => decide (0 < cc0N bs c0) &&
         winOKN bs tn td (tn * (9 * cc0N bs c0) + 17 * SC * td) (td * (9 * cc0N bs c0))
     | _ => false)

theorem rCheckN_imp (bs : List (ℕ × ℕ)) (b : NBase) (tn td : ℕ) (h : rCheckN bs b tn td = true) :
    rCheck (bs.map bq) (toBase b) tn td = true := by
  cases b with
  | no => simp [rCheckN] at h
  | bd _ _ => simp [rCheckN] at h
  | ub c0 =>
    simp only [rCheckN, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨h3, h6⟩, hc0, hw⟩ := h
    obtain ⟨hb1, hd1, -⟩ := winOKN_le hw
    have hwi := winOKN_imp hw
    have hS := SC_posQ
    have htd : (td : ℚ) ≠ 0 := by exact_mod_cast hb1.ne'
    have hcc : (cc0N bs c0 : ℚ) ≠ 0 := by exact_mod_cast hc0.ne'
    simp only [rCheck, toBase, Bool.and_eq_true, decide_eq_true_eq, List.length_map, cc0_map]
    refine ⟨⟨h3, h6⟩, tq_pos hc0, ?_⟩
    have e : (tn : ℚ) / td + 17 / (9 * tq (cc0N bs c0)) =
        ((tn * (9 * cc0N bs c0) + 17 * SC * td : ℕ) : ℚ) / ((td * (9 * cc0N bs c0) : ℕ) : ℚ) := by
      unfold tq; push_cast; field_simp
    rw [e]
    exact hwi

def rCheckKN : NSt → ℕ → Bool
  | .node bs b, pl =>
    match decList 8 pl with
    | tn :: td :: _ => rCheckN bs b tn td
    | _ => false
  | _, _ => false

theorem rCheckKN_imp (s : NSt) (pl : ℕ) (h : rCheckKN s pl = true) : rCheckK (toK s) pl = true := by
  cases s with
  | gch _ _ _ _ => simp [rCheckKN] at h
  | node bs b =>
    simp only [rCheckKN] at h
    simp only [toK, rCheckK]
    rcases hd : decList 8 pl with _ | ⟨tn, _ | ⟨td, l⟩⟩
    · rw [hd] at h; simp at h
    · rw [hd] at h; simp at h
    · rw [hd] at h
      simp only at h ⊢
      exact rCheckN_imp bs b tn td h

def rLeafN : Leaf nFrame where
  check := rCheckKN
  sound := fun s pl h => rLeaf.sound (toK s) pl (rCheckKN_imp s pl h)

end Delta5.K6.Fast3

#print axioms Delta5.K6.Fast3.fLeafNS
#print axioms Delta5.K6.Fast3.cLeafN
#print axioms Delta5.K6.Fast3.rLeafN
