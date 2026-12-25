/-
  Delta5/New/B/Corner: ROUND7/WOW_A/PROOFS.md, Theorems 1a, 1d, Lemma MW, Theorem 2(a,b,d),
  Corollary 3d.

  Free-arc condition, arc form: `FATat N δ e` says some `t ∈ R_N` and some centre `y` leave the
  open arc `(y - δ, y + δ)` free of the offsets `t e_i mod 1`, i.e. `δ ≤ nd (t e_i - y)` for all
  `i`.  (This is "maxgap ≥ 2δ" of WOW_A; the equivalence is the elementary net/gap remark of
  WOW_A section 0 and is not formalised: everything below is stated and proved in arc form.)

  * `thm1a`   large-speed barrier: covering of `[L,∞)^d` gives a lonely time for every positive `w`.
  * `thm1d`   `N_d = N` finite gives LRC at level `δ_d` for every `d+1` positive speeds.
  * `thm2a`   failure of FAT at `E` makes the whole ray `L·1 + E` uncovered.
  * `thm2d`   covering of `[1,∞)^d` in `N` rounds implies FAT at every `E ≥ 0`.
  * `mw`      Lemma MW (moving witness).
  * `thm2b`   strict FAT at `E` covers the far ray.
  * `cor3d`   integer offsets, near-equal speeds: one round.
  Together `thm2a`/`thm2b` are the equal-speed-corner / free-arc equivalence.
-/
import LRSpectrumFull.Delta5.New.B.ConjL

open CoveringAtInfinity (Covered riffordN delta delta_pos mem_K_of_le_nd le_nd_of_mem_K K KRounds
  admissible)

namespace Delta5.NewB

lemma mem_admissible_of_eq {d n : ℕ} (h : riffordN d = (n : ℕ∞)) : n ∈ admissible d := by
  have hne : ((fun n : ℕ => (n : ℕ∞)) '' admissible d).Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    intro he
    unfold riffordN at h
    rw [he] at h
    simp at h
  have hmem := csInf_mem hne
  rw [← riffordN, h] at hmem
  obtain ⟨m, hm, hmn⟩ := hmem
  have : m = n := by simpa using hmn
  subst this
  exact hm

lemma le_of_mem_KRounds {N : ℕ} {δ t : ℝ} (h : t ∈ KRounds N δ) : δ ≤ t := by
  obtain ⟨k, _, h1, _⟩ := h
  have : (0 : ℝ) ≤ k := k.cast_nonneg
  linarith

lemma good_of_mem_KRounds {N : ℕ} {δ t : ℝ} (hδ : 0 < δ) (h : t ∈ KRounds N δ) : δ ≤ nd t := by
  obtain ⟨k, _, h1, h2⟩ := h
  exact le_nd_of_mem_K hδ ⟨k, h1, h2⟩

/-- **Theorem 1a** (large-speed barrier). -/
theorem thm1a {d N : ℕ} {δ L : ℝ} (hδ : 0 < δ) (hL : 0 < L)
    (hcov : ∀ z : Fin d → ℝ, (∀ i, L ≤ z i) → Covered N δ z)
    (w : Fin d → ℝ) (m : ℝ) (hm : 0 < m) (hw : ∀ i, m ≤ w i) :
    ∃ s, 0 < s ∧ ∀ i, δ ≤ nd (s * w i) := by
  obtain ⟨t, ht, hK⟩ := hcov (fun i => L * w i / m)
    (fun i => by rw [le_div_iff₀ hm]; nlinarith [hw i])
  have htpos : 0 < t := lt_of_lt_of_le hδ (le_of_mem_KRounds ht)
  refine ⟨t * L / m, div_pos (mul_pos htpos hL) hm, fun i => ?_⟩
  have h := le_nd_of_mem_K hδ (hK i)
  rw [show t * (L * w i / m) = t * L / m * w i by ring] at h
  exact h

/-- **Theorem 1d.** `N_d = N` gives, for all `d + 1` positive speeds `v₀ ≤ v_i`, a time at which
all of them are at distance `≥ δ_d` from the integers. -/
theorem thm1d {d N : ℕ} (hN : riffordN d = (N : ℕ∞)) (v0 : ℝ) (hv0 : 0 < v0) (v : Fin d → ℝ)
    (hv : ∀ i, v0 ≤ v i) :
    ∃ s, 0 < s ∧ delta d ≤ nd (s * v0) ∧ ∀ i, delta d ≤ nd (s * v i) := by
  obtain ⟨_, hcov⟩ := mem_admissible_of_eq hN
  obtain ⟨t, ht, hK⟩ := hcov (fun i => v i / v0) (fun i => by rw [le_div_iff₀ hv0]; linarith [hv i])
  have hδ := delta_pos d
  have htpos : 0 < t := lt_of_lt_of_le hδ (le_of_mem_KRounds ht)
  refine ⟨t / v0, div_pos htpos hv0, ?_, fun i => ?_⟩
  · rw [div_mul_cancel₀ t hv0.ne']; exact good_of_mem_KRounds hδ ht
  · have h := le_nd_of_mem_K hδ (hK i)
    rw [show t * (v i / v0) = t / v0 * v i by ring] at h
    exact h

/-- The free-arc condition FAT_N at the offset vector `e` (arc form). -/
def FATat (N : ℕ) (δ : ℝ) {d : ℕ} (e : Fin d → ℝ) : Prop :=
  ∃ t ∈ KRounds N δ, ∃ y : ℝ, ∀ i, δ ≤ nd (t * e i - y)

/-- **Theorem 2(a).** If FAT_N fails at `e`, no point `L·1 + e` of the ray is covered. -/
theorem thm2a {N d : ℕ} {δ : ℝ} (hδ : 0 < δ) (e : Fin d → ℝ) (hfail : ¬ FATat N δ e) (L : ℝ) :
    ¬ Covered N δ (fun i => L + e i) := by
  rintro ⟨t, ht, hK⟩
  apply hfail
  refine ⟨t, ht, -(L * t), fun i => ?_⟩
  have h := le_nd_of_mem_K hδ (hK i)
  rw [show t * e i - -(L * t) = t * (L + e i) by ring]
  exact h

/-- **Theorem 2(d).** Covering `[1,∞)^d` in `N` rounds forces FAT_N at every `e ≥ 0`. -/
theorem thm2d {N d : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (hcov : ∀ z : Fin d → ℝ, (∀ i, 1 ≤ z i) → Covered N δ z)
    (e : Fin d → ℝ) (he : ∀ i, 0 ≤ e i) : FATat N δ e := by
  by_contra hf
  exact thm2a hδ e hf 1 (hcov _ (fun i => by linarith [he i]))

/-- `N_d = N` gives FAT_N at level `δ_d` at every `e ≥ 0` (used for `d = 5, 6`). -/
theorem fat_of_riffordN {d N : ℕ} (hN : riffordN d = (N : ℕ∞)) (e : Fin d → ℝ)
    (he : ∀ i, 0 ≤ e i) : FATat N (delta d) e :=
  thm2d (delta_pos d) (mem_admissible_of_eq hN).2 e he

/-- **Lemma MW** (moving witness).  A window `[a, a + 1/L] ⊆ R_N`, a time `t₀` in it, and a free
arc of half-width `δ + ε/L` around `α` at `t₀` give covering of `L·1 + e` in `N` rounds. -/
theorem mw {N d : ℕ} {δ L eps a t0 α : ℝ} (hδ : 0 < δ) (hL : 0 < L) (e : Fin d → ℝ)
    (he : ∀ i, 0 ≤ e i) (heps : ∀ i, e i ≤ eps)
    (hwin : ∀ t, a ≤ t → t ≤ a + 1 / L → t ∈ KRounds N δ)
    (ht0 : a ≤ t0) (ht0' : t0 ≤ a + 1 / L)
    (hgap : ∀ i, δ + eps / L ≤ nd (t0 * e i - α)) :
    Covered N δ (fun i => L + e i) := by
  set n : ℤ := ⌈L * a + α⌉ with hn
  set t : ℝ := ((n : ℝ) - α) / L with htdef
  have hn1 : L * a + α ≤ n := Int.le_ceil _
  have hn2 : (n : ℝ) < L * a + α + 1 := Int.ceil_lt_add_one _
  have hLt : L * t = n - α := by rw [htdef]; field_simp
  have hta : a ≤ t := by
    rw [htdef, le_div_iff₀ hL]; linarith
  have hta' : t ≤ a + 1 / L := by
    rw [htdef, div_le_iff₀ hL, add_mul, one_div, inv_mul_cancel₀ hL.ne']; linarith
  have htmem := hwin t hta hta'
  have htpos : 0 ≤ t := by have := le_of_mem_KRounds htmem; linarith
  refine ⟨t, htmem, fun i => ?_⟩
  have hx : t * (L + e i) = (t * e i - α) + ((n : ℤ) : ℝ) := by linear_combination hLt
  have hlip := nd_le_add (t * e i - α) (t0 * e i - α)
  have hd : |t0 * e i - α - (t * e i - α)| ≤ eps / L := by
    rw [show t0 * e i - α - (t * e i - α) = (t0 - t) * e i by ring, abs_mul, abs_of_nonneg (he i)]
    have h1 : |t0 - t| ≤ 1 / L := abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
    calc |t0 - t| * e i ≤ (1 / L) * eps :=
          mul_le_mul h1 (heps i) (he i) (by positivity)
      _ = eps / L := by ring
  have hg := hgap i
  apply mem_K_of_le_nd (mul_nonneg htpos (by linarith [he i]))
  rw [nd_eq_cai, hx, nd_add_int]
  linarith

/-- **Theorem 2(b)** (strict FAT gives the far ray).  The strict free arc is given with an explicit
margin `g > 0` (equivalent to strictness for a finite family). -/
theorem thm2b {N d : ℕ} {δ eps g t0 α : ℝ} (hδ : 0 < δ) (hδ2 : δ < 1 / 2) (e : Fin d → ℝ)
    (he : ∀ i, 0 ≤ e i) (heps : ∀ i, e i ≤ eps) (hg : 0 < g)
    (ht0 : t0 ∈ KRounds N δ) (hgap : ∀ i, δ + g ≤ nd (t0 * e i - α)) :
    ∃ L0, ∀ L, L0 ≤ L → Covered N δ (fun i => L + e i) := by
  obtain ⟨k, hkN, hk1, hk2⟩ := ht0
  refine ⟨max (max (eps / g) 1) (1 / (1 - 2 * δ)), fun L hL => ?_⟩
  have hL1 : 1 ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hL
  have hLpos : 0 < L := by linarith
  have hw : (0 : ℝ) < 1 - 2 * δ := by linarith
  have hLw : 1 / L ≤ 1 - 2 * δ := by
    have h := le_trans (le_max_right _ _) hL
    rw [div_le_iff₀ hLpos]; rw [div_le_iff₀ hw] at h; linarith
  have hepsL : ∀ i : Fin d, eps / L ≤ g := by
    intro i
    have h0 : 0 ≤ eps := (he i).trans (heps i)
    have h := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL
    rw [div_le_iff₀ hLpos]; rw [div_le_iff₀ hg] at h; nlinarith
  set a := min t0 ((k : ℝ) + 1 - δ - 1 / L) with ha
  have ha1 : (k : ℝ) + δ ≤ a := le_min hk1 (by linarith)
  have ha2 : a + 1 / L ≤ (k : ℝ) + 1 - δ := by
    have := min_le_right t0 ((k : ℝ) + 1 - δ - 1 / L); linarith
  have hat0 : a ≤ t0 := min_le_left _ _
  have hat0' : t0 ≤ a + 1 / L := by
    rcases min_choice t0 ((k : ℝ) + 1 - δ - 1 / L) with h | h
    · rw [ha, h]; have : 0 < 1 / L := by positivity
      linarith
    · rw [ha, h]; linarith
  refine mw hδ hLpos e he heps (a := a) (t0 := t0) (α := α)
    (fun t h1 h2 => ⟨k, hkN, by linarith, by linarith⟩) hat0 hat0' (fun i => ?_)
  linarith [hgap i, hepsL i]

lemma nd_quarter : nd (1 / 4) = 1 / 4 :=
  le_antisymm (nd_le_self (by norm_num)) (le_nd_of_mem (by norm_num) (by norm_num) (by norm_num))

lemma nd_half_nat_sub_quarter (m : ℕ) : nd ((1 / 2 : ℝ) * m - 1 / 4) = 1 / 4 := by
  rcases Nat.even_or_odd m with ⟨r, rfl⟩ | ⟨r, rfl⟩
  · have : (1 / 2 : ℝ) * ((r + r : ℕ) : ℝ) - 1 / 4 = -(1 / 4) + ((r : ℤ) : ℝ) := by push_cast; ring
    rw [this, nd_add_int, nd_neg, nd_quarter]
  · have : (1 / 2 : ℝ) * ((2 * r + 1 : ℕ) : ℝ) - 1 / 4 = 1 / 4 + ((r : ℤ) : ℝ) := by push_cast; ring
    rw [this, nd_add_int, nd_quarter]

/-- **Corollary 3d** (integer offsets, near-equal speeds, one round).  Level `1/D`, `D ≥ 4`;
speeds `L + e_i` with `e_i ∈ ℕ`, `L ≥ 2D/(D-2)`, `e_i ≤ (1/4 - 1/D) L`. -/
theorem cor3d {d : ℕ} {D L : ℝ} (hD : 4 ≤ D) (e : Fin d → ℕ)
    (hL : 2 * D / (D - 2) ≤ L) (he : ∀ i, (e i : ℝ) ≤ (1 / 4 - 1 / D) * L) :
    Covered 1 (1 / D) (fun i => L + (e i : ℝ)) := by
  have hD2 : 0 < D - 2 := by linarith
  have hδ : (0 : ℝ) < 1 / D := by positivity
  have hLpos : 0 < L := lt_of_lt_of_le (by positivity) hL
  have hinv : 1 / L ≤ 1 / 2 - 1 / D := by
    rw [div_le_iff₀ hLpos]
    rw [div_le_iff₀ hD2] at hL
    have : (1 / 2 - 1 / D) * L = L * (D - 2) / (2 * D) := by field_simp
    rw [this, le_div_iff₀ (by positivity)]; linarith
  refine mw (eps := (1 / 4 - 1 / D) * L) (a := 1 / 2) (t0 := 1 / 2) (α := 1 / 4) hδ hLpos _
    (fun i => Nat.cast_nonneg _) he (fun t h1 h2 => ⟨0, by norm_num, ?_, ?_⟩) le_rfl
    (by linarith [show (0:ℝ) < 1 / L by positivity]) (fun i => ?_)
  · push_cast
    have : 1 / D ≤ 1 / 4 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  · push_cast; linarith
  · rw [nd_half_nat_sub_quarter]
    rw [show (1 / 4 - 1 / D) * L / L = 1 / 4 - 1 / D by field_simp]
    linarith

end Delta5.NewB
