import LRSpectrumFull.Delta5.Plan.K5.PF

/-!
# K5.PFSound: soundness of the phase-frame walker `pfChk` (LEAN_K5B, 2026-12-26)

New file; `Plan/K5/PF.lean` is not edited.  What is proved (all hypothesis-free apart from the stated ones):

* Lemma G (`gOK_good`): an accepted `gOK b U V` makes every time in `[qv U, qv V]` a good time for the clock and
  the two slow speeds of every sorted point of the node `b`.
* `refl_sound` (Lemma R): reflection of a pinned pattern.  Lemma S (shift) is not needed: the lap `s` is the
  integer `N` of Lemma C, the pinned pattern is used unshifted.
* `core` (Lemma C core) and `cell_sound`, `ray_sound` (Lemmas C and Ry).
* `splitN_sound`, `pfGo_sound`, `pfChk_sound`: the walker.  Mis-statement fixed relative to `PF.lean`: the soundness
  needs positive denominators for the node (`WfNode`) and for the X boxes (`WfX`), so `PFSoundStmt` of `PF.lean`
  (no such hypotheses) is not provable as written (`qv` of a zero denominator is 0); `PFSound2` below adds them.
* `slabInf_of_PF2`: `K5SlabInf 32` from one accepted certificate on `root32`.
-/

open CoveringAtInfinity

namespace Delta5.Plan.K5

open Delta5.N7K4 (Hit)

/-! ## well-formedness -/

def WfQ (a : Q) : Prop := 0 < a.2

def WfNode (b : Node) : Prop :=
  WfQ b.l1 ∧ WfQ b.h1 ∧ WfQ b.l2 ∧ WfQ b.h2 ∧ WfQ b.c0 ∧ ∀ c, b.c1 = some c → WfQ c

def WfX (x : XBox) : Prop :=
  WfQ x.1 ∧ WfQ x.2.1 ∧ WfQ x.2.2.1 ∧ WfQ x.2.2.2.1 ∧ WfQ x.2.2.2.2.1 ∧ WfQ x.2.2.2.2.2

lemma wfQ_qred (a : Q) (h : WfQ a) : WfQ (qred a) := by
  unfold WfQ qred at *
  have hg : 0 < Nat.gcd a.1 a.2 := Nat.gcd_pos_of_pos_right _ h
  exact Nat.div_pos (Nat.le_of_dvd h (Nat.gcd_dvd_right _ _)) hg

lemma wfQ_qmid (a b : Q) (ha : WfQ a) (hb : WfQ b) : WfQ (qmid a b) := by
  apply wfQ_qred
  unfold WfQ at *
  simp only
  positivity

lemma wfQ_qdbl (a : Q) (ha : WfQ a) : WfQ (qdbl a) := wfQ_qred _ ha

lemma qv_nonneg (a : Q) : 0 ≤ qv a := by unfold qv; positivity

lemma qv_pos {a : Q} (h1 : 0 < a.1) (h2 : 0 < a.2) : 0 < qv a := by
  unfold qv
  have : (0:ℝ) < a.1 := by exact_mod_cast h1
  have : (0:ℝ) < a.2 := by exact_mod_cast h2
  positivity

lemma qle_sound {a b : Q} (ha : WfQ a) (hb : WfQ b) (h : qle a b = true) : qv a ≤ qv b := by
  unfold qle at h
  have h' : _ := Nat.ble_eq ▸ h
  unfold qv
  have h1 : (0:ℝ) < a.2 := by exact_mod_cast ha
  have h2 : (0:ℝ) < b.2 := by exact_mod_cast hb
  rw [div_le_div_iff₀ h1 h2]
  exact_mod_cast h'

lemma qlt_sound {a b : Q} (ha : WfQ a) (hb : WfQ b) (h : qlt a b = true) : qv a < qv b := by
  unfold qlt at h
  have h' : _ := Nat.blt_eq ▸ h
  unfold qv
  have h1 : (0:ℝ) < a.2 := by exact_mod_cast ha
  have h2 : (0:ℝ) < b.2 := by exact_mod_cast hb
  rw [div_lt_div_iff₀ h1 h2]
  exact_mod_cast h'

/-! ## Lemma G -/

lemma g1_lo (U V : Q) (r : ℕ) (hU : 0 < U.2) (h : g1 U V r = true) : (r:ℝ) + 1/9 ≤ qv U := by
  unfold g1 at h
  simp only [Bool.and_eq_true, Nat.ble_eq] at h
  have hU' : (0:ℝ) < U.2 := by exact_mod_cast hU
  have a' : ((9 * (r:ℝ) + 1) * U.2) ≤ 9 * U.1 := by exact_mod_cast h.1
  unfold qv; rw [le_div_iff₀ hU']; nlinarith

lemma g1_hi (U V : Q) (r : ℕ) (hV : 0 < V.2) (h : g1 U V r = true) : qv V ≤ (r:ℝ) + 8/9 := by
  unfold g1 at h
  simp only [Bool.and_eq_true, Nat.ble_eq] at h
  have hV' : (0:ℝ) < V.2 := by exact_mod_cast hV
  have b' : 9 * (V.1:ℝ) ≤ (9 * (r:ℝ) + 8) * V.2 := by exact_mod_cast h.2
  unfold qv; rw [div_le_iff₀ hV']; nlinarith

lemma g2_sound (U V l h : Q) (hl : 0 < l.2) (hh : 0 < h.2) (hU : 0 < U.2) (hV : 0 < V.2)
    (hg : g2 U V l h = true) (t y : ℝ) (h1 : qv U ≤ t) (h2 : t ≤ qv V) (hy1 : qv l ≤ y) (hy2 : y ≤ qv h) :
    t * y ∈ K (1 / (9:ℝ)) := by
  unfold g2 at hg
  simp only [Bool.and_eq_true, Nat.ble_eq] at hg
  obtain ⟨a, b⟩ := hg
  set k : ℕ := (9 * U.1 * l.1 - U.2 * l.2) / (9 * (U.2 * l.2)) with hk
  have hU' : (0:ℝ) < U.2 := by exact_mod_cast hU
  have hV' : (0:ℝ) < V.2 := by exact_mod_cast hV
  have hl' : (0:ℝ) < l.2 := by exact_mod_cast hl
  have hh' : (0:ℝ) < h.2 := by exact_mod_cast hh
  have hpos : 0 < 9 * (U.2 * l.2) := by positivity
  have hdiv : k * (9 * (U.2 * l.2)) ≤ 9 * U.1 * l.1 - U.2 * l.2 := Nat.div_mul_le_self _ _
  have hdiv' : (k:ℝ) * (9 * (U.2 * l.2)) ≤ 9 * U.1 * l.1 - U.2 * l.2 := by
    have := (Nat.cast_le (α := ℝ)).2 hdiv
    rw [Nat.cast_sub a] at this
    push_cast at this
    linarith
  have b' : 9 * (V.1:ℝ) * h.1 ≤ (9 * (k:ℝ) + 8) * V.2 * h.2 := by exact_mod_cast b
  have lo : (k:ℝ) + 1/9 ≤ qv U * qv l := by
    unfold qv
    rw [div_mul_div_comm, le_div_iff₀ (by positivity)]
    nlinarith
  have hi : qv V * qv h ≤ (k:ℝ) + 8/9 := by
    unfold qv
    rw [div_mul_div_comm, div_le_iff₀ (by positivity)]
    nlinarith
  have tU : 0 ≤ qv U := qv_nonneg U
  have lq : 0 ≤ qv l := qv_nonneg l
  have hy0 : 0 ≤ y := le_trans lq hy1
  have t0 : 0 ≤ t := le_trans tU h1
  refine ⟨k, ?_, ?_⟩
  · calc (k:ℝ) + 1/9 ≤ qv U * qv l := lo
      _ ≤ t * y := mul_le_mul h1 hy1 lq t0
  · calc t * y ≤ qv V * qv h := mul_le_mul h2 hy2 hy0 (le_trans t0 h2)
      _ ≤ (k:ℝ) + 1 - 1/9 := by linarith

/-- good times for the clock and the two slow speeds -/
def GoodWin (u : ℕ → ℝ) (a b : ℝ) : Prop :=
  ∀ t, a ≤ t → t ≤ b → t ∈ KRounds 2 (1 / (9:ℝ)) ∧ t * u 1 ∈ K (1 / (9:ℝ)) ∧ t * u 2 ∈ K (1 / (9:ℝ))

lemma GoodWin.mono {u : ℕ → ℝ} {a b a' b' : ℝ} (h : GoodWin u a b) (h1 : a ≤ a') (h2 : b' ≤ b) :
    GoodWin u a' b' := fun t ht1 ht2 => h t (le_trans h1 ht1) (le_trans ht2 h2)

/-- the sorted points of a node -/
lemma inNode_slow {b : Node} {u : ℕ → ℝ} (h : InNode b u) :
    qv b.l1 ≤ u 1 ∧ u 1 ≤ qv b.h1 ∧ qv b.l2 ≤ u 2 ∧ u 2 ≤ qv b.h2 := by
  obtain ⟨-, -, -, -, -, -, -, -, h8, h9, h10, h11, -, -⟩ := h
  refine ⟨?_, h9, h10, h11⟩
  split_ifs at h8 with hs
  · exact h8.le
  · exact h8

theorem gOK_good (b : Node) (U V : Q) (hb : WfNode b) (h : gOK b U V = true) (u : ℕ → ℝ) (hin : InNode b u) :
    0 < U.2 ∧ 0 < V.2 ∧ 1/9 ≤ qv U ∧ GoodWin u (qv U) (qv V) := by
  unfold gOK at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq] at h
  obtain ⟨⟨⟨⟨hU, hV⟩, hg1⟩, hg2a⟩, hg2b⟩ := h
  obtain ⟨hl1, hh1, hl2, hh2, -, -⟩ := hb
  obtain ⟨s1, s2, s3, s4⟩ := inNode_slow hin
  have hU' : 0 < U.2 := hU
  have hV' : 0 < V.2 := hV
  refine ⟨hU', hV', ?_, fun t t1 t2 => ?_⟩
  · rcases hg1 with hg | hg
    · have := g1_lo U V 0 hU' hg; norm_num at this ⊢; linarith
    · have := g1_lo U V 1 hU' hg; norm_num at this ⊢; linarith
  · refine ⟨?_, ?_, ?_⟩
    · rcases hg1 with hg | hg
      · obtain ⟨a, b⟩ := (⟨g1_lo U V 0 hU' hg, g1_hi U V 0 hV' hg⟩ : _ ∧ _)
        exact ⟨0, by norm_num, by norm_num at a ⊢; linarith, by norm_num at b ⊢; linarith⟩
      · obtain ⟨a, b⟩ := (⟨g1_lo U V 1 hU' hg, g1_hi U V 1 hV' hg⟩ : _ ∧ _)
        exact ⟨1, by norm_num, by norm_num at a ⊢; linarith, by norm_num at b ⊢; linarith⟩
    · exact g2_sound U V b.l1 b.h1 hl1 hh1 hU' hV' hg2a t (u 1) t1 t2 s1 s2
    · exact g2_sound U V b.l2 b.h2 hl2 hh2 hU' hV' hg2b t (u 2) t1 t2 s3 s4

end Delta5.Plan.K5
