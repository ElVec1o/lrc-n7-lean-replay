import LRSpectrumFull.Delta5.N7.AccArc
import LRSpectrumFull.Delta5.K6.Leaves

/-!
# N7.Acc2Cover: the V (virtual window) leaf for the K = 6 frame, built on `cover_piece_sound`

* `coverEnd_sound_real`: real-valued form of `coverEnd_sound`.
* Window provider for kind V (FABLE_K6 Lemma V): a robust window `(p, q)`, a lap `n` and the piece `[al, be]` of the sixth
  runner give the fragment `[max p ((n+1/9)/x), min q ((n+8/9)/x)]` for every `x ∈ [al, be]`; its enclosure is
  `(U, W) = (max p ((n+1/9)/al), min q ((n+8/9)/be))` (`U > W` allowed).  Admissibility is checked in Lean.
* `vCheck`: level 5, base `bd al be`; certificate = windows, lap pairs, pieces for `v2 ≥ al` (constant `c = 0`), tail window
  (`U < W`, `β (W - U) ≥ 2/9`).  `vCheck_sound : vCheck … = true → NodeSem bs (bd al be)`.
* `vLeaf : Leaf k6Frame` with a payload decoder (untrusted).
Kinds B, M, N, T, E, F are already instances in `K6/Leaves.lean` (LEAN_K6LEAVES); they are the `U ≤ W` robust case
(`robust_arc` / `winOK_sound`).  No sorry, no axiom, no native_decide.  Written 2026-12-26 (Sonnet 5.5).
-/

open CoveringAtInfinity Delta5.Plan.All Delta5.New.A Delta5.K6

namespace Delta5.N7acc

theorem coverEnd_sound_real (c : ℚ) (wins : List (ℚ × ℚ)) :
    ∀ (ps : List Piece) (α β : ℚ), coverEnd c wins α ps = some β → ∀ y : ℝ, (α : ℝ) ≤ y →
      (∃ p ∈ ps, ∃ a : ℚ, pieceOK c wins a p = true ∧ (a : ℝ) ≤ y ∧ y ≤ (p.b : ℝ)) ∨ (β : ℝ) ≤ y := by
  intro ps
  induction ps with
  | nil =>
    intro α β h y hy
    simp only [coverEnd, Option.some.injEq] at h
    subst h
    right; exact hy
  | cons p ps ih =>
    intro α β h y hy
    simp only [coverEnd] at h
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      rcases le_or_gt y (p.b : ℝ) with hyb | hyb
      · left; exact ⟨p, List.mem_cons_self .., α, hc.1, hy, hyb⟩
      · rcases ih p.b β h y hyb.le with ⟨q, hq, a, ha⟩ | hb
        · left; exact ⟨q, List.mem_cons_of_mem _ hq, a, ha⟩
        · right; exact hb
    · exact absurd h (by simp)

/-- window data `(p, q, n)` from the certificate pairs `(j, n)` -/
def triOf (W : List (ℚ × ℚ)) (prs : List (ℕ × ℤ)) : List (ℚ × ℚ × ℤ) :=
  prs.filterMap (fun jn => (W[jn.1]?).map (fun w => (w.1, w.2, jn.2)))

def virt (al be : ℚ) (e : ℚ × ℚ × ℤ) : ℚ × ℚ :=
  (max e.1 (((e.2.2 : ℚ) + 1 / 9) / al), min e.2.1 (((e.2.2 : ℚ) + 8 / 9) / be))

def adm (al be : ℚ) (e : ℚ × ℚ × ℤ) : Bool :=
  decide (0 ≤ e.2.2) && decide (e.1 * be ≤ (e.2.2 : ℚ) + 8 / 9) && decide ((e.2.2 : ℚ) + 1 / 9 ≤ e.2.1 * al)

lemma triOf_mem (W : List (ℚ × ℚ)) (prs : List (ℕ × ℤ)) (e : ℚ × ℚ × ℤ) (he : e ∈ triOf W prs) :
    (e.1, e.2.1) ∈ W := by
  unfold triOf at he
  rw [List.mem_filterMap] at he
  obtain ⟨jn, -, h⟩ := he
  cases hw : W[jn.1]? with
  | none => rw [hw] at h; simp at h
  | some w =>
    rw [hw] at h
    simp only [Option.map_some, Option.some.injEq] at h
    subst h
    exact List.mem_of_getElem? hw

def vCheck (bs : List (ℚ × ℚ)) (b : Base) (W : List (ℚ × ℚ)) (prs : List (ℕ × ℤ)) (ps : List Piece) (tk : ℕ) : Bool :=
  match b with
  | .bd al be =>
    decide (bs.length = 5) && decide (0 < al) && decide (al ≤ be) &&
    W.all (fun w => winOK bs w.1 w.2) && (triOf W prs).all (adm al be) &&
    (match coverEnd 0 ((triOf W prs).map (virt al be)) al ps with
     | some β => match ((triOf W prs).map (virt al be))[tk]? with
        | some (U, Wv) => decide (U < Wv) && decide (2 / 9 ≤ β * (Wv - U))
        | none => false
     | none => false)
  | _ => false

theorem vCheck_sound (bs : List (ℚ × ℚ)) (b : Base) (W : List (ℚ × ℚ)) (prs : List (ℕ × ℤ)) (ps : List Piece) (tk : ℕ)
    (h : vCheck bs b W prs ps tk = true) : NodeSem bs b := by
  cases b with
  | ub c0 => simp [vCheck] at h
  | no => simp [vCheck] at h
  | bd al be =>
  simp only [vCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨h5, hal⟩, halbe⟩, hW⟩, hadm⟩, hcov⟩ := h
  set tri := triOf W prs with htri
  set wins := tri.map (virt al be) with hwins
  intro z hz hpos hB hbz
  have hx0 : (0 : ℝ) < al := by exact_mod_cast hal
  set x := z bs.length with hxdef
  set y := z (bs.length + 1) with hydef
  have hxy : x ≤ y := hz (Nat.le_succ _)
  have hax : (al : ℝ) ≤ x := hbz.1
  have hxb : x ≤ (be : ℝ) := hbz.2
  have hxpos : 0 < x := lt_of_lt_of_le hx0 hax
  have hay : (al : ℝ) ≤ y := le_trans hax hxy
  -- fragments
  let u : ℕ → ℝ := fun k => ((tri[k]?).map (fun e => max (e.1 : ℝ) (((e.2.2 : ℝ) + 1 / 9) / x))).getD 0
  let w : ℕ → ℝ := fun k => ((tri[k]?).map (fun e => min (e.2.1 : ℝ) (((e.2.2 : ℝ) + 8 / 9) / x))).getD 0
  have hWin : ∀ ww ∈ W, winOK bs ww.1 ww.2 = true := fun ww hw => List.all_eq_true.1 hW ww hw
  have hadm' : ∀ e ∈ tri, adm al be e = true := fun e he => List.all_eq_true.1 hadm e he
  -- the finishing step: a good time of the fragment of window `k` that is good for `y`
  have fin : ∀ k e, tri[k]? = some e → ∀ τ, u k ≤ τ → τ ≤ w k → 1 / 9 ≤ nd (y * τ) → Lonely z := by
    intro k e hk τ h1 h2 hg
    have hu : u k = max (e.1 : ℝ) (((e.2.2 : ℝ) + 1 / 9) / x) := by simp [u, hk]
    have hw : w k = min (e.2.1 : ℝ) (((e.2.2 : ℝ) + 8 / 9) / x) := by simp [w, hk]
    rw [hu] at h1; rw [hw] at h2
    have hmem := List.mem_of_getElem? hk
    have hwin := hWin _ (triOf_mem W prs e hmem)
    have hp : (e.1 : ℝ) ≤ τ := le_trans (le_max_left _ _) h1
    have hq : τ ≤ (e.2.1 : ℝ) := le_trans h2 (min_le_left _ _)
    have hA : ((e.2.2 : ℝ) + 1 / 9) / x ≤ τ := le_trans (le_max_right _ _) h1
    have hB' : τ ≤ ((e.2.2 : ℝ) + 8 / 9) / x := le_trans h2 (min_le_right _ _)
    have hA' : (e.2.2 : ℝ) + 1 / 9 ≤ τ * x := by rwa [div_le_iff₀ hxpos] at hA
    have hB'' : τ * x ≤ (e.2.2 : ℝ) + 8 / 9 := by rwa [le_div_iff₀ hxpos] at hB'
    have hw' := winOK_sound hwin hz hpos hB τ hp hq
    refine ⟨τ, hw'.1, fun j hj => ?_⟩
    rcases lt_trichotomy j bs.length with hj' | rfl | hj'
    · exact hw'.2 j hj'
    · exact nd_win e.2.2 _ hA' hB''
    · have : j = bs.length + 1 := by omega
      subst this
      rw [mul_comm]; exact hg
  -- window fragments are non-empty and sandwiched by the enclosure
  have hu_ : ∀ k (U Wv : ℚ), wins[k]? = some (U, Wv) → u k ≤ U ∧ (Wv : ℝ) ≤ w k ∧ u k ≤ w k := by
    intro k U Wv hk
    have hk' : ∃ e, tri[k]? = some e ∧ virt al be e = (U, Wv) := by
      rw [hwins] at hk
      cases hh : tri[k]? with
      | none => rw [List.getElem?_map, hh] at hk; simp at hk
      | some e =>
        rw [List.getElem?_map, hh] at hk
        simp only [Option.map_some, Option.some.injEq] at hk
        exact ⟨e, rfl, hk⟩
    obtain ⟨e, hk1, hk2⟩ := hk'
    have hmem := List.mem_of_getElem? hk1
    have hwin := hWin _ (triOf_mem W prs e hmem)
    have hp1 := (winOK_basic hwin)
    have ha := hadm' e hmem
    simp only [adm, Bool.and_eq_true, decide_eq_true_eq] at ha
    obtain ⟨⟨hn0, hpb⟩, hqa⟩ := ha
    simp only [virt, Prod.mk.injEq] at hk2
    obtain ⟨hU, hWv⟩ := hk2
    have hn0R : (0 : ℝ) ≤ e.2.2 := by exact_mod_cast hn0
    have hpbR : (e.1 : ℝ) * be ≤ (e.2.2 : ℝ) + 8 / 9 := by
      have := qle hpb; push_cast at this; linarith
    have hqaR : (e.2.2 : ℝ) + 1 / 9 ≤ (e.2.1 : ℝ) * al := by
      have := qle hqa; push_cast at this; linarith
    have hpq : (e.1 : ℝ) ≤ e.2.1 := by exact_mod_cast hp1.2
    have hp0 : (0 : ℝ) ≤ e.1 := by
      have : (1 / 9 : ℝ) ≤ e.1 := by have := qle hp1.1; push_cast at this; linarith
      linarith
    have hu' : u k = max (e.1 : ℝ) (((e.2.2 : ℝ) + 1 / 9) / x) := by simp [u, hk1]
    have hw' : w k = min (e.2.1 : ℝ) (((e.2.2 : ℝ) + 8 / 9) / x) := by simp [w, hk1]
    refine ⟨?_, ?_, ?_⟩
    · rw [hu', ← hU]; push_cast
      apply max_le_max le_rfl
      exact div_le_div_of_nonneg_left (by linarith) hx0 hax
    · rw [hw', ← hWv]; push_cast
      apply min_le_min le_rfl
      exact div_le_div_of_nonneg_left (by linarith) hxpos hxb
    · rw [hu', hw']
      apply max_le
      · apply le_min hpq
        rw [le_div_iff₀ hxpos]; nlinarith
      · apply le_min
        · rw [div_le_iff₀ hxpos]; nlinarith
        · exact div_le_div_of_nonneg_right (by linarith) hxpos.le
  -- cover of `y`
  cases hce : coverEnd 0 wins al ps with
  | none => rw [hce] at hcov; simp at hcov
  | some β =>
    rw [hce] at hcov
    rcases coverEnd_sound_real 0 wins ps al β hce y hay with ⟨p, hpm, a, hp, h1, h2⟩ | hβ
    · obtain ⟨τ, t1, t2, tg, -⟩ := cover_piece_sound 0 wins p a hp y h1 h2 u w hu_ (fun _ => True)
        (fun s e hse _ => ⟨s, le_rfl, hse, trivial⟩)
      have hk : ∃ e, tri[p.k]? = some e := by
        unfold pieceOK at hp
        cases hh : wins[p.k]? with
        | none => rw [hh] at hp; simp at hp
        | some _ =>
          rw [hwins, List.getElem?_map] at hh
          cases h' : tri[p.k]? with
          | none => rw [h'] at hh; simp at hh
          | some e => exact ⟨e, rfl⟩
      obtain ⟨e, he⟩ := hk
      exact fin p.k e he τ t1 t2 tg
    · cases htk : wins[tk]? with
      | none => rw [htk] at hcov; simp at hcov
      | some UW =>
        obtain ⟨U, Wv⟩ := UW
        rw [htk] at hcov
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcov
        obtain ⟨hUW, hlen⟩ := hcov
        obtain ⟨huU, hWw, huw⟩ := hu_ tk U Wv htk
        have hk : ∃ e, tri[tk]? = some e := by
          rw [hwins, List.getElem?_map] at htk
          cases h' : tri[tk]? with
          | none => rw [h'] at htk; simp at htk
          | some e => exact ⟨e, rfl⟩
        obtain ⟨e, he⟩ := hk
        have hUWR : (U : ℝ) < Wv := by exact_mod_cast hUW
        have hlenR : (2 / 9 : ℝ) ≤ β * (Wv - U) := by
          have := qle hlen; push_cast at this; linarith
        have hlen' : 2 / 9 ≤ y * ((Wv : ℝ) - U) :=
          le_trans hlenR (mul_le_mul_of_nonneg_right hβ (by linarith))
        obtain ⟨τ, t1, t2, tg⟩ := tail_good y (u tk) (w tk) U Wv (lt_of_lt_of_le hx0 hay) huU hWw hUWR hlen'
        exact fin tk e he τ t1 t2 tg

/-! ## payload decoding (untrusted) -/

def parsePieces : List ℕ → List Piece
  | bn :: bd :: k :: n :: l => ⟨(bn : ℚ) / bd, k, (n : ℤ)⟩ :: parsePieces l
  | _ => []

/-- V payload: `[k, (un, ud, wn, wd) × k, tk, np, (j, n) × np, (bn, bd, k, n) × …]`. -/
def vLeafCheck (bs : List (ℚ × ℚ)) (b : Base) (pl : ℕ) : Bool :=
  match decList 4096 pl with
  | k :: rest =>
    match parseWins k rest with
    | some (W, tk :: np :: r) =>
      vCheck bs b W ((parsePairs (r.take (2 * np))).map (fun p => (p.1, (p.2 : ℤ)))) (parsePieces (r.drop (2 * np))) tk
    | _ => false
  | [] => false

theorem vLeafCheck_sound (bs : List (ℚ × ℚ)) (b : Base) (pl : ℕ) (h : vLeafCheck bs b pl = true) :
    NodeSem bs b := by
  unfold vLeafCheck at h
  split at h
  · split at h
    · exact vCheck_sound _ _ _ _ _ _ h
    · simp at h
  · simp at h

/-- kind V (tag 8): virtual-window pair leaf at level 5. -/
def vCheckK : KSt → ℕ → Bool
  | .node bs b, pl => vLeafCheck bs b pl
  | _, _ => false

def vLeaf : Leaf k6Frame where
  check := vCheckK
  sound := by
    intro s pl h
    cases s with
    | node bs b => exact vLeafCheck_sound bs b pl h
    | gch _ _ _ _ => simp [vCheckK] at h

/-- the K = 6 leaf list extended by V (tag 8) -/
def k6LeavesV : List (Leaf k6Frame) := k6Leaves ++ [vLeaf]

end Delta5.N7acc

#print axioms Delta5.N7acc.coverEnd_sound_real
#print axioms Delta5.N7acc.vCheck_sound
#print axioms Delta5.N7acc.vLeaf
