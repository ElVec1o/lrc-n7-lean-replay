import LRSpectrumFull.Delta5.K6.Fast.NB

/-!
# Delta5.K6.Fast.NC: the integer leaves M, N, B, T, E, F and the integer walker (LEAN_K6TOK, 2026-12-26)

Every integer leaf test implies the corresponding rational leaf test of `Delta5.K6.Leaves` on `toK s`
(`mCheckN_imp`, ...), so its soundness is that of the Opus seat's leaf.  The payload decoders `decList`,
`parsePairs` are the Opus seat's; `parseWinsN` keeps the window numbers as naturals.
-/

open CoveringAtInfinity Delta5.Plan.All Delta5.K6

namespace Delta5.K6.Fast

def fNeedK : ℕ → ℕ
  | 0 => 0
  | 1 => 2
  | 2 => 4
  | 3 => 10
  | _ => 9000

lemma fNeed_ge (m : ℕ) : fNeed (m + 4) = 1000 := rfl

lemma fNeedK_ge (m : ℕ) : fNeedK (m + 4) = 9000 := rfl

lemma fNeed_eq (m : ℕ) : fNeed m = (fNeedK m : ℚ) / 9 := by
  match m with
  | 0 => norm_num [fNeed, fNeedK]
  | 1 => norm_num [fNeed, fNeedK]
  | 2 => norm_num [fNeed, fNeedK]
  | 3 => norm_num [fNeed, fNeedK]
  | m + 4 => rw [fNeed_ge, fNeedK_ge]; norm_num

def parseWinsN : ℕ → List ℕ → Option (List (ℕ × ℕ × ℕ × ℕ) × List ℕ)
  | 0, l => some ([], l)
  | k + 1, a :: b :: c :: d :: l =>
    match parseWinsN k l with
    | some (W, r) => some ((a, b, c, d) :: W, r)
    | none => none
  | _ + 1, _ => none

lemma parseWins_eq : ∀ (k : ℕ) (l : List ℕ),
    parseWins k l = (parseWinsN k l).map (fun p => (p.1.map wq, p.2))
  | 0, l => rfl
  | k + 1, l => by
    rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, l⟩⟩⟩⟩
    · rfl
    · rfl
    · rfl
    · rfl
    · simp only [parseWins, parseWinsN]
      rw [parseWins_eq k l]
      cases parseWinsN k l <;> simp [wq]

/-! ## sweep leaf -/

def baseCheckN (bs : List (ℕ × ℕ)) (W : List (ℕ × ℕ × ℕ × ℕ)) (ch : List (ℕ × ℕ)) (tj tN : ℕ) :
    NBase → Bool
  | .bd c0 c1 => chainN W (fNeedK (6 - bs.length)) c1 SC (cc0N bs c0) SC ch
  | .ub c0 => decide (bs.length = 6) && (match W[tj]? with
      | some (a, b, c, d) => decide (0 < b) && decide (0 < c) && decide (0 < d) &&
          decide ((10 + 9 * tN) * a * d ≤ (8 + 9 * tN) * c * b) &&
          chainN W 0 ((9 * tN + 1) * d) (9 * c) (cc0N bs c0) SC ch
      | none => false)
  | .no => false

def swCheckN (bs : List (ℕ × ℕ)) (b : NBase) (W : List (ℕ × ℕ × ℕ × ℕ)) (ch : List (ℕ × ℕ)) (tj tN : ℕ) :
    Bool :=
  decide (4 ≤ bs.length) && decide (bs.length ≤ 6) &&
    W.all (fun w => winOKN bs w.1 w.2.1 w.2.2.1 w.2.2.2) && baseCheckN bs W ch tj tN b

theorem baseCheckN_imp (bs : List (ℕ × ℕ)) (W : List (ℕ × ℕ × ℕ × ℕ)) (ch : List (ℕ × ℕ)) (tj tN : ℕ)
    (b : NBase) (h : baseCheckN bs W ch tj tN b = true) :
    baseCheck (bs.map bq) (W.map wq) ch tj tN (toBase b) = true := by
  cases b with
  | no => simp [baseCheckN] at h
  | bd c0 c1 =>
    simp only [baseCheckN] at h
    simp only [baseCheck, toBase, List.length_map, cc0_map, fNeed_eq]
    exact chainN_imp W _ c1 SC SC_pos ch _ SC SC_pos h
  | ub c0 =>
    simp only [baseCheckN, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨h6, hm⟩ := h
    simp only [baseCheck, toBase, List.length_map, h6, decide_true, Bool.true_and]
    cases hw : W[tj]? with
    | none => rw [hw] at hm; simp at hm
    | some w =>
      obtain ⟨a, b, c, d⟩ := w
      rw [hw] at hm
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
      obtain ⟨⟨⟨⟨hb, hc⟩, hd⟩, hineq⟩, hch⟩ := hm
      have hbq : (0 : ℚ) < b := by exact_mod_cast hb
      have hcq : (0 : ℚ) < c := by exact_mod_cast hc
      have hdq : (0 : ℚ) < d := by exact_mod_cast hd
      have hw' : (W.map wq)[tj]? = some (wq (a, b, c, d)) := by simp [List.getElem?_map, hw]
      have hch' := chainN_imp W 0 ((9 * tN + 1) * d) (9 * c) (by omega) ch _ SC SC_pos hch
      rw [show ((0 : ℕ) : ℚ) / 9 = 0 by simp] at hch'
      have hhi : (((9 * tN + 1 : ℚ)) / (9 * ((c : ℚ) / d))) = (((9 * tN + 1) * d : ℕ) : ℚ) / ((9 * c : ℕ) : ℚ) := by
        push_cast; field_simp
      have key : (10 : ℚ) * ((a : ℚ) / b) - 8 * ((c : ℚ) / d) ≤ 9 * tN * ((c : ℚ) / d - (a : ℚ) / b) := by
        have e : 9 * (tN : ℚ) * ((c : ℚ) / d - (a : ℚ) / b) - (10 * ((a : ℚ) / b) - 8 * ((c : ℚ) / d))
            = ((8 + 9 * tN) * c * b - (10 + 9 * tN) * a * d) / (b * d) := by
          field_simp; ring
        have hnn : (0 : ℚ) ≤ ((8 + 9 * tN) * c * b - (10 + 9 * tN) * a * d) / (b * d) := by
          apply div_nonneg _ (by positivity)
          have : ((10 + 9 * tN) * a * d : ℚ) ≤ (8 + 9 * tN) * c * b := by exact_mod_cast hineq
          linarith
        linarith
      rw [hw']
      simp only [wq, Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨key, ?_⟩
      rw [hhi, cc0_map]
      exact hch'

theorem swCheckN_imp (bs : List (ℕ × ℕ)) (b : NBase) (W : List (ℕ × ℕ × ℕ × ℕ)) (ch : List (ℕ × ℕ))
    (tj tN : ℕ) (h : swCheckN bs b W ch tj tN = true) :
    swCheck (bs.map bq) (toBase b) (W.map wq) ch tj tN = true := by
  simp only [swCheckN, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h4, h6⟩, hW⟩, hb⟩ := h
  simp only [swCheck, Bool.and_eq_true, decide_eq_true_eq, List.length_map]
  refine ⟨⟨⟨h4, h6⟩, ?_⟩, baseCheckN_imp bs W ch tj tN b hb⟩
  rw [List.all_eq_true]
  intro w hw
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hw
  obtain ⟨a, b', c, d⟩ := x
  exact winOKN_imp (List.all_eq_true.1 hW (a, b', c, d) hx)

def swLeafCheckN (bs : List (ℕ × ℕ)) (b : NBase) (pl : ℕ) : Bool :=
  match decList 4096 pl with
  | k :: rest =>
    match parseWinsN k rest with
    | some (W, tj :: tN :: r) => swCheckN bs b W (parsePairs r) tj tN
    | _ => false
  | [] => false

theorem swLeafCheckN_imp (bs : List (ℕ × ℕ)) (b : NBase) (pl : ℕ) (h : swLeafCheckN bs b pl = true) :
    swLeafCheck (bs.map bq) (toBase b) pl = true := by
  unfold swLeafCheckN at h
  unfold swLeafCheck
  cases hd : decList 4096 pl with
  | nil => rw [hd] at h; simp at h
  | cons k rest =>
    rw [hd] at h
    simp only at h
    dsimp only
    rw [parseWins_eq]
    cases hp : parseWinsN k rest with
    | none => rw [hp] at h; simp at h
    | some p =>
      obtain ⟨W, r⟩ := p
      rw [hp] at h
      simp only [Option.map_some]
      rcases r with _ | ⟨tj, _ | ⟨tN, r'⟩⟩
      · simp at h
      · simp at h
      · simp only at h ⊢
        exact swCheckN_imp bs b W (parsePairs r') tj tN h

/-! ## F, B, E, T -/

def baseLoN : NBase → Option ℕ
  | .bd c _ => some c
  | .ub c => some c
  | .no => none

lemma baseLo_toBase (b : NBase) : baseLo (toBase b) = (baseLoN b).map tq := by
  cases b <;> rfl

lemma tq_pos {x : ℕ} (h : 0 < x) : 0 < tq x := by
  unfold tq; have := SC_posQ; have : (0 : ℚ) < x := by exact_mod_cast h
  positivity

lemma winOKN_le {bs : List (ℕ × ℕ)} {a b c d : ℕ} (h : winOKN bs a b c d = true) :
    0 < b ∧ 0 < d ∧ a * d ≤ c * b := by
  simp only [winOKN, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hb, hd⟩, _⟩, h2⟩, _⟩, _⟩ := h
  exact ⟨hb, hd, h2⟩

def fCheckN (bs : List (ℕ × ℕ)) (b : NBase) (a1 b1 c1 d1 : ℕ) : Bool :=
  decide (4 ≤ bs.length) && decide (bs.length ≤ 6) && winOKN bs a1 b1 c1 d1 &&
    (match baseLoN b with
     | some c => decide (0 < cc0N bs c) &&
         decide (fNeedK (7 - bs.length) * SC * b1 * d1 ≤ 9 * cc0N bs c * (c1 * b1 - a1 * d1))
     | none => false)

theorem fCheckN_imp (bs : List (ℕ × ℕ)) (b : NBase) (a1 b1 c1 d1 : ℕ) (h : fCheckN bs b a1 b1 c1 d1 = true) :
    fCheck (bs.map bq) (toBase b) ((a1 : ℚ) / b1) ((c1 : ℚ) / d1) = true := by
  simp only [fCheckN, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h4, h6⟩, hwin⟩, hm⟩ := h
  obtain ⟨hb1, hd1, hle⟩ := winOKN_le hwin
  have hb1q : (0 : ℚ) < b1 := by exact_mod_cast hb1
  have hd1q : (0 : ℚ) < d1 := by exact_mod_cast hd1
  simp only [fCheck, Bool.and_eq_true, decide_eq_true_eq, List.length_map, baseLo_toBase]
  refine ⟨⟨⟨h4, h6⟩, winOKN_imp hwin⟩, ?_⟩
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
    rw [hsub, fNeed_eq]
    unfold tq
    rw [div_mul_div_comm, div_le_div_iff₀ (by norm_num) (by have := SC_posQ; push_cast; positivity)]
    have hlenq : ((fNeedK (7 - bs.length) : ℕ) : ℚ) * SC * b1 * d1
        ≤ 9 * (cc0N bs c : ℚ) * ((c1 * b1 - a1 * d1 : ℕ) : ℚ) := by exact_mod_cast hlen
    push_cast at hlenq ⊢
    linarith

def eCheckN (bs : List (ℕ × ℕ)) (b : NBase) : Bool :=
  (clampN 0 bs).any (fun c => decide (c.2 < c.1)) ||
    (match b with
     | .bd _ c1 => decide (c1 < lastLoN 0 bs)
     | _ => false)

theorem eCheckN_imp (bs : List (ℕ × ℕ)) (b : NBase) (h : eCheckN bs b = true) :
    eCheck (bs.map bq) (toBase b) = true := by
  simp only [eCheckN, Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq] at h
  simp only [eCheck, Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq]
  rcases h with ⟨c, hc, hlt⟩ | h
  · left
    refine ⟨bq c, ?_, ?_⟩
    · rw [clamp_map]; exact List.mem_map.2 ⟨c, hc, rfl⟩
    · exact tq_lt.2 hlt
  · right
    cases b with
    | bd c0 c1 =>
      have h' : c1 < lastLoN 0 bs := by simpa using h
      simp only [toBase, decide_eq_true_eq]
      have := lastLo_map bs 0
      rw [tq_zero] at this
      rw [this]
      exact tq_lt.2 h'
    | ub _ => simp at h
    | no => simp at h

def mCheckN : NSt → ℕ → Bool
  | .node bs b, pl => decide (bs.length = 6) && swLeafCheckN bs b pl
  | _, _ => false

def nCheckN : NSt → ℕ → Bool
  | .node bs b, pl => decide (bs.length = 4 ∨ bs.length = 5) && swLeafCheckN bs b pl
  | _, _ => false

def bCheckN : NSt → ℕ → Bool
  | .node bs _, pl => decide (bs.length = 7) &&
      (match decList 8 pl with
       | a :: d :: _ => winOKN bs a d a d
       | _ => false)
  | _, _ => false

def tCheckN : NSt → ℕ → Bool
  | .gch bs _ _ r, _ => decide (7 < bs.length + r)
  | _, _ => false

def eCheckKN : NSt → ℕ → Bool
  | .node bs b, _ => eCheckN bs b
  | _, _ => false

def fCheckKN : NSt → ℕ → Bool
  | .node bs b, pl =>
    match decList 8 pl with
    | a :: b' :: c :: d :: _ => fCheckN bs b a b' c d
    | _ => false
  | _, _ => false

theorem mCheckN_imp (s : NSt) (pl : ℕ) (h : mCheckN s pl = true) : mCheck (toK s) pl = true := by
  cases s with
  | gch _ _ _ _ => simp [mCheckN] at h
  | node bs b =>
    simp only [mCheckN, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [toK, mCheck, Bool.and_eq_true, decide_eq_true_eq, List.length_map]
    exact ⟨h.1, swLeafCheckN_imp bs b pl h.2⟩

theorem nCheckN_imp (s : NSt) (pl : ℕ) (h : nCheckN s pl = true) : nCheck (toK s) pl = true := by
  cases s with
  | gch _ _ _ _ => simp [nCheckN] at h
  | node bs b =>
    simp only [nCheckN, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [toK, nCheck, Bool.and_eq_true, decide_eq_true_eq, List.length_map]
    exact ⟨h.1, swLeafCheckN_imp bs b pl h.2⟩

theorem bCheckN_imp (s : NSt) (pl : ℕ) (h : bCheckN s pl = true) : bCheck (toK s) pl = true := by
  cases s with
  | gch _ _ _ _ => simp [bCheckN] at h
  | node bs b =>
    simp only [bCheckN, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨h7, hm⟩ := h
    simp only [toK, bCheck, Bool.and_eq_true, decide_eq_true_eq, List.length_map]
    refine ⟨h7, ?_⟩
    rcases hd : decList 8 pl with _ | ⟨a, _ | ⟨d, l⟩⟩
    · rw [hd] at hm; simp at hm
    · rw [hd] at hm; simp at hm
    · rw [hd] at hm
      simp only at hm ⊢
      exact winOKN_imp hm

theorem tCheckN_imp (s : NSt) (pl : ℕ) (h : tCheckN s pl = true) : tCheck (toK s) pl = true := by
  cases s with
  | node _ _ => simp [tCheckN] at h
  | gch bs p q r =>
    simp only [tCheckN, decide_eq_true_eq] at h
    simp only [toK, tCheck, decide_eq_true_eq, List.length_map]
    exact h

theorem eCheckKN_imp (s : NSt) (pl : ℕ) (h : eCheckKN s pl = true) : eCheckK (toK s) pl = true := by
  cases s with
  | gch _ _ _ _ => simp [eCheckKN] at h
  | node bs b =>
    simp only [eCheckKN] at h
    simp only [toK, eCheckK]
    exact eCheckN_imp bs b h

theorem fCheckKN_imp (s : NSt) (pl : ℕ) (h : fCheckKN s pl = true) : fCheckK (toK s) pl = true := by
  cases s with
  | gch _ _ _ _ => simp [fCheckKN] at h
  | node bs b =>
    simp only [fCheckKN] at h
    simp only [toK, fCheckK]
    rcases hd : decList 8 pl with _ | ⟨a, _ | ⟨b', _ | ⟨c, _ | ⟨d, l⟩⟩⟩⟩
    · rw [hd] at h; simp at h
    · rw [hd] at h; simp at h
    · rw [hd] at h; simp at h
    · rw [hd] at h; simp at h
    · rw [hd] at h
      simp only at h ⊢
      exact fCheckN_imp bs b a b' c d h

def mLeafN : Leaf nFrame where
  check := mCheckN
  sound := fun s pl h => mLeaf.sound (toK s) pl (mCheckN_imp s pl h)

def nLeafN : Leaf nFrame where
  check := nCheckN
  sound := fun s pl h => nLeaf.sound (toK s) pl (nCheckN_imp s pl h)

def bLeafN : Leaf nFrame where
  check := bCheckN
  sound := fun s pl h => bLeaf.sound (toK s) pl (bCheckN_imp s pl h)

def tLeafN : Leaf nFrame where
  check := tCheckN
  sound := fun s pl h => tLeaf.sound (toK s) pl (tCheckN_imp s pl h)

def eLeafN : Leaf nFrame where
  check := eCheckKN
  sound := fun s pl h => eLeaf.sound (toK s) pl (eCheckKN_imp s pl h)

def fLeafN : Leaf nFrame where
  check := fCheckKN
  sound := fun s pl h => fLeaf.sound (toK s) pl (fCheckKN_imp s pl h)

/-- leaf kinds, tags `2 … 7`: M, N, B, T, E, F (integer versions) -/
def nLeaves : List (Leaf nFrame) := [mLeafN, nLeafN, bLeafN, tLeafN, eLeafN, fLeafN]

/-- **Soundness of the integer K = 6 walker** (any decoder, any fuel): `toK root` has the meaning `KSem`. -/
theorem n_chk_sound (H : List NSt) (next : ℕ → Option (ℕ × ℕ × ℕ)) (fuel : ℕ) (root : NSt) (c : ℕ)
    (h : chk nFrame nLeaves H next fuel root c = true) (hH : NAllSem H) : KSem (toK root) :=
  chk_sound nFrame nLeaves H next fuel root c h hH.all

end Delta5.K6.Fast
