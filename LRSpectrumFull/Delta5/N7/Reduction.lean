import LRSpectrumFull.Delta5.N7.Basic
import LRSpectrumFull.Sext6.Gen.Height
import LRSpectrumFull.Delta2Wall1D

/-!
# Seven speeds, part 1: `LRC 7` and `X9` give `N_7 ≤ (9·72^7)^7`

`riffordN_seven_le_of_X9` takes two hypotheses, both discharged elsewhere:
* `Sext6.LRC 7` (seven speeds, eight runners), proved in `Delta5.N7.LRC7`;
* `X9` (no primitive tight set of eight speeds contains a multiple of `9`), proved in `Delta5.N7.Sieve`
  and `Delta5.N7.Main` from forty per-prime certificates.

Steps: height bound for tight sets (`tight_bound`), explicit tilt `1/(9·72^7)` for non-tight sets
(`tilt_of_nontight`), the filter at `3` (`three_prime_to_three`, used by the sieve), residues mod `9`
(`unit_classes_hit`, `one_one_pair`), the local box of Lemma Y2 (`localBox_of_pair`), Theorem X with
a local box (`theoremX_local`), and the bound (`riffordN_seven_le_of_X9`).

No `sorry`, no `native_decide`, no axiom.
-/

open CoveringAtInfinity LRSpectrumFull

namespace Delta5.N7

/-- `S` is tight: no time puts every runner strictly beyond `1/9`. -/
def Tight (S : Finset ℕ) : Prop := ¬ ∃ t : ℝ, ∀ v ∈ S, delta 7 < nd (t * (v : ℝ))

/-- **Hypothesis X9.** No primitive tight 8-set contains a multiple of `9`. -/
def X9 : Prop := ∀ S : Finset ℕ, PrimSet 7 S → Tight S → ∀ w ∈ S, ¬ 9 ∣ w

lemma delta_seven : delta 7 = 1 / 9 := by unfold delta; norm_num

lemma nd_eq_nearest (x : ℝ) : nd x = nearestIntDist x := by
  unfold nd nearestIntDist
  exact abs_sub_round_eq_min x

/-! ## Bridge to `ML` -/

lemma exists_time_of_lt_ML {k : ℕ} (v : Fin (k + 1) → ℤ) {c : ℝ} (h : c < ML v) :
    ∃ t : ℝ, ∀ i, c < nd (t * (v i : ℝ)) := by
  obtain ⟨y, ⟨t, rfl⟩, hy⟩ := exists_lt_of_lt_csSup (Set.range_nonempty (gap v)) h
  refine ⟨t, fun i => ?_⟩
  rw [nd_eq_nearest, mul_comm]
  exact lt_of_lt_of_le hy (gap_le v t i)

section Speeds

variable {S : Finset ℕ} (hS : PrimSet 7 S)

/-- The speeds of a primitive 8-set as an integer vector. -/
def vec (S : Finset ℕ) (h : S.card = 8) : Fin (7 + 1) → ℤ := fun i => (S.orderEmbOfFin h i : ℤ)

include hS

lemma vec_surj : ∀ x ∈ S, ∃ i, vec S hS.1 i = (x : ℤ) := by
  intro x hx
  have : x ∈ Set.range (S.orderEmbOfFin hS.1) := by
    rw [Finset.range_orderEmbOfFin]; exact hx
  obtain ⟨i, hi⟩ := this
  exact ⟨i, by unfold vec; rw [hi]⟩

lemma vec_mem (i : Fin (7 + 1)) : ∃ x ∈ S, vec S hS.1 i = (x : ℤ) :=
  ⟨_, Finset.orderEmbOfFin_mem _ _ _, rfl⟩

lemma vec_pos (i : Fin (7 + 1)) : 0 < vec S hS.1 i := by
  obtain ⟨x, hx, e⟩ := vec_mem hS i
  rw [e]; exact_mod_cast hS.2.1 x hx

lemma vec_primitive : Sext6.Primitive (vec S hS.1) := by
  intro d hd
  have : d ∣ S.gcd id := Finset.dvd_gcd (fun x hx => by
    obtain ⟨i, hi⟩ := vec_surj hS x hx
    have h := hd i
    rw [hi] at h
    exact_mod_cast h)
  rw [hS.2.2] at this
  exact Nat.dvd_one.1 this

lemma time_of_lt_ML {c : ℝ} (h : c < ML (vec S hS.1)) :
    ∃ t : ℝ, ∀ x ∈ S, c < nd (t * (x : ℝ)) := by
  obtain ⟨t, ht⟩ := exists_time_of_lt_ML _ h
  refine ⟨t, fun x hx => ?_⟩
  obtain ⟨i, hi⟩ := vec_surj hS x hx
  have := ht i
  rwa [hi, Int.cast_natCast] at this

/-- Height: a speed above `Q^7` forces `ML > τ`, when `τ + 1/(2Q) ≤ 1/8`. -/
lemma lt_ML_of_large (h7 : Sext6.LRC 7) (Q : ℕ) (hQ : 0 < Q) (τ : ℝ)
    (hτ : τ + 1 / (2 * (Q : ℝ)) ≤ 1 / 8) {x : ℕ} (hx : x ∈ S) (hbig : Q ^ 7 < x) :
    τ < ML (vec S hS.1) := by
  by_contra hle
  push Not at hle
  obtain ⟨i, hi⟩ := vec_surj hS x hx
  have := Sext6.heightBound_gen 7 Q (by norm_num) hQ h7 τ (le_trans hτ (by norm_num))
    (vec S hS.1) (vec_pos hS) (vec_primitive hS) hle i
  rw [hi] at this
  have h' : x ≤ Q ^ 7 := by exact_mod_cast this
  omega

/-- A tight set has all speeds at most `36^7`. -/
lemma tight_bound (h7 : Sext6.LRC 7) (ht : Tight S) : ∀ x ∈ S, x ≤ 36 ^ 7 := by
  intro x hx
  by_contra hbig
  push Not at hbig
  have := lt_ML_of_large hS h7 36 (by norm_num) (1 / 9) (by norm_num) hx hbig
  obtain ⟨t, h⟩ := time_of_lt_ML hS this
  exact ht ⟨t, fun v hv => by rw [delta_seven]; exact h v hv⟩

end Speeds

/-! ## L2: uniform tilt -/

/-- Some maximizer is `a / (v i + v j)` (argument of `ML_attained_rational_pair`). -/
theorem attained_pair {k : ℕ} (v : Fin (k + 1) → ℤ) (hv : ∀ i, 0 < v i) :
    ∃ (i j : Fin (k + 1)) (a : ℤ), gap v ((a : ℝ) / ((v i + v j : ℤ) : ℝ)) = ML v := by
  obtain ⟨s, _, hgap, i, j, hfi, hfj⟩ := exists_wall_maximizer v hv
  have h1 : (v i : ℝ) * s - (⌊(v i : ℝ) * s⌋ : ℝ) = ML v := (Int.self_sub_floor _).trans hfi
  have h2 : (v j : ℝ) * s - (⌊(v j : ℝ) * s⌋ : ℝ) = 1 - ML v :=
    (Int.self_sub_floor _).trans hfj
  have hbR : (0 : ℝ) < ((v i + v j : ℤ) : ℝ) := by
    have h : (0 : ℤ) < v i + v j := add_pos (hv i) (hv j)
    exact_mod_cast h
  have hs : s = ((⌊(v i : ℝ) * s⌋ + ⌊(v j : ℝ) * s⌋ + 1 : ℤ) : ℝ) / ((v i + v j : ℤ) : ℝ) := by
    rw [eq_div_iff (ne_of_gt hbR)]
    push_cast
    linarith
  exact ⟨i, j, ⌊(v i : ℝ) * s⌋ + ⌊(v j : ℝ) * s⌋ + 1, by rw [← hs]; exact hgap⟩

/-- Move a time into `[0, 1/2]` without changing any distance. -/
lemma reduce_time (t : ℝ) : ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 / 2 ∧ ∀ v : ℕ, nd (s * v) = nd (t * v) := by
  refine ⟨|t - round t|, abs_nonneg _, abs_sub_round t, fun v => ?_⟩
  have h : nd ((t - round t) * v) = nd (t * v) := by
    have e : (t - round t) * v = t * v + ((-(round t * (v : ℤ)) : ℤ) : ℝ) := by
      push_cast; ring
    rw [e, nd_add_int]
  rcases abs_cases (t - round t) with ⟨e, _⟩ | ⟨e, _⟩
  · rw [e, h]
  · rw [e, neg_mul, nd_neg, h]

lemma tilt_of_time {d : ℕ} {S : Finset ℕ} (hS : S.Nonempty) {η g t : ℝ} (hη : 0 ≤ η)
    (hg : η / 2 ≤ g) (hd : 0 < delta d + g)
    (ht : ∀ v ∈ S, delta d + g ≤ nd (t * (v : ℝ))) : TiltGe η d S := by
  obtain ⟨s, s0, s2, hs⟩ := reduce_time t
  have hs0 : 0 < s := by
    rcases s0.lt_or_eq with h | h
    · exact h
    · obtain ⟨v, hv⟩ := hS
      have h1 := ht v hv
      rw [← hs v, ← h, zero_mul] at h1
      have : nd (0 : ℝ) = 0 := by simp [nd]
      linarith
  refine ⟨s, hs0, s2, fun v hv => ?_⟩
  have h1 : η * s ≤ η * (1 / 2) := mul_le_mul_of_nonneg_left s2 hη
  rw [hs v]
  linarith [ht v hv]

/-- The explicit tilt `1 / (9 * 72^7)`. -/
def M : ℕ := 9 * 72 ^ 7

lemma M_pos : 0 < M := by unfold M; positivity

lemma tilt_of_nontight (h7 : Sext6.LRC 7) {S : Finset ℕ} (hS : PrimSet 7 S) (hnt : ¬ Tight S) :
    TiltGe (1 / (M : ℝ)) 7 S := by
  have hne : S.Nonempty := Finset.card_pos.1 (by rw [hS.1]; norm_num)
  have hMr : (M : ℝ) = 9 * 72 ^ 7 := by unfold M; push_cast; ring
  have hη : (0 : ℝ) ≤ 1 / (M : ℝ) := by positivity
  by_cases hbig : ∃ x ∈ S, 72 ^ 7 < x
  · obtain ⟨x, hx, hb⟩ := hbig
    have := lt_ML_of_large hS h7 72 (by norm_num) (1 / 9 + 1 / 144) (by norm_num) hx hb
    obtain ⟨t, h⟩ := time_of_lt_ML hS this
    refine tilt_of_time (g := 1 / 144) (t := t) hne hη ?_ ?_ (fun v hv => ?_)
    · rw [hMr]; norm_num
    · rw [delta_seven]; norm_num
    · rw [delta_seven]; exact (h v hv).le
  · push Not at hbig
    -- `ML v > 1/9`, and `ML` is attained at a time with denominator a pair sum
    unfold Tight at hnt
    push Not at hnt
    obtain ⟨t0, h0⟩ := hnt
    have hML : (1 : ℝ) / 9 < ML (vec S hS.1) := by
      have h1 : (1 : ℝ) / 9 < gap (vec S hS.1) t0 := by
        unfold gap
        rw [Finset.lt_inf'_iff]
        intro i _
        obtain ⟨x, hx, e⟩ := vec_mem hS i
        rw [← nd_eq_nearest, e, Int.cast_natCast, mul_comm, ← delta_seven]
        exact h0 x hx
      exact lt_of_lt_of_le h1 (le_csSup (bddAbove_range_gap _) ⟨t0, rfl⟩)
    obtain ⟨i, j, a, hgap⟩ := attained_pair (vec S hS.1) (vec_pos hS)
    set q : ℤ := vec S hS.1 i + vec S hS.1 j with hq
    have hq0 : 0 < q := add_pos (vec_pos hS i) (vec_pos hS j)
    have hqle : q ≤ 2 * 72 ^ 7 := by
      have hb : ∀ k, vec S hS.1 k ≤ 72 ^ 7 := fun k => by
        obtain ⟨x, hx, e⟩ := vec_mem hS k
        rw [e]; exact_mod_cast hbig x hx
      have := hb i
      have := hb j
      omega
    have hqr : (0 : ℝ) < q := by exact_mod_cast hq0
    have hqle' : (q : ℝ) ≤ 2 * 72 ^ 7 := by exact_mod_cast hqle
    have key : ∀ k, (1 : ℝ) / 9 + 1 / (9 * q)
        ≤ nd (((a : ℝ) / q) * (vec S hS.1 k : ℝ)) := by
      intro k
      have h1 : (1 : ℝ) / 9 < nd (((a : ℝ) / q) * (vec S hS.1 k : ℝ)) := by
        rw [nd_eq_nearest, mul_comm]
        exact lt_of_lt_of_le (hgap ▸ hML) (gap_le _ _ _)
      obtain ⟨n, hn⟩ : ∃ n : ℤ, nd (((a : ℝ) / q) * (vec S hS.1 k : ℝ)) = (n : ℝ) / q := by
        set r : ℤ := round (((a : ℝ) / q) * (vec S hS.1 k : ℝ)) with hr
        refine ⟨|a * vec S hS.1 k - r * q|, ?_⟩
        unfold nd
        rw [← hr, Int.cast_abs]
        have e : ((a : ℝ) / q) * (vec S hS.1 k : ℝ) - r
            = ((a * vec S hS.1 k - r * q : ℤ) : ℝ) / q := by
          push_cast; field_simp
        rw [e, abs_div, abs_of_pos hqr]
      rw [hn] at h1 ⊢
      rw [div_lt_div_iff₀ (by norm_num) hqr] at h1
      have h2 : (q : ℤ) < n * 9 := by
        have : (q : ℝ) < (n : ℝ) * 9 := by linarith
        exact_mod_cast this
      have h3 : q + 1 ≤ n * 9 := by omega
      have h4 : (q : ℝ) + 1 ≤ (n : ℝ) * 9 := by exact_mod_cast h3
      have e : (1 : ℝ) / 9 + 1 / (9 * q) = (q + 1) / (9 * q) := by field_simp
      rw [e, div_le_div_iff₀ (by positivity) hqr]
      nlinarith
    refine tilt_of_time (g := 1 / (9 * q)) (t := (a : ℝ) / q) hne hη ?_ ?_ (fun x hx => ?_)
    · rw [div_div, hMr]
      apply one_div_le_one_div_of_le (by positivity)
      linarith
    · rw [delta_seven]; positivity
    · obtain ⟨k, hk⟩ := vec_surj hS x hx
      have := key k
      rw [hk, Int.cast_natCast] at this
      rw [delta_seven]; exact this


/-! ## L4: the filter at the prime 3 -/

lemma third_shift (x : ℝ) {w : ℕ} (hw : ¬ 3 ∣ w) {j k : ℕ} (hj : j < 3) (hk : k < 3)
    (hjk : j ≠ k) (h1 : nd ((x + j) / 3 * w) ≤ 1 / 9) (h2 : nd ((x + k) / 3 * w) ≤ 1 / 9) :
    False := by
  unfold nd at h1 h2
  set m := round ((x + j) / 3 * w)
  set n := round ((x + k) / 3 * w)
  set z : ℤ := ((j : ℤ) - k) * w - 3 * (m - n) with hz
  have hz0 : z ≠ 0 := by
    intro h
    have h3 : (3 : ℤ) ∣ ((j : ℤ) - k) * w := ⟨m - n, by omega⟩
    rcases (Int.prime_three.dvd_or_dvd h3) with h4 | h4
    · omega
    · exact hw (by exact_mod_cast h4)
  have hz1 : (1 : ℝ) ≤ |(z : ℝ)| := by
    have : 1 ≤ |z| := Int.one_le_abs hz0
    exact_mod_cast this
  have e : (z : ℝ) = 3 * (((x + j) / 3 * w - m) - ((x + k) / 3 * w - n)) := by
    rw [hz]; push_cast; ring
  have h3 := abs_sub ((x + j) / 3 * (w : ℝ) - m) ((x + k) / 3 * w - n)
  rw [e, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)] at hz1
  linarith

/-- **L4.** A primitive tight 8-set has at least three speeds prime to `3`. -/
theorem three_prime_to_three (h7 : Sext6.LRC 7) {S : Finset ℕ} (hS : PrimSet 7 S)
    (ht : Tight S) : 3 ≤ (S.filter (fun w => ¬ 3 ∣ w)).card := by
  by_contra hlt
  push Not at hlt
  set A := S.filter (fun w => 3 ∣ w) with hA
  set B := S.filter (fun w => ¬ 3 ∣ w) with hB
  have hAB : A.card + B.card = 8 := by
    rw [hA, hB, Finset.card_filter_add_card_filter_not, hS.1]
  have hA7 : A.card ≤ 7 := by
    by_contra h
    have hAS : A = S := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by
      rw [hS.1]; omega)
    have : 3 ∣ S.gcd id := Finset.dvd_gcd (fun x hx => by
      rw [← hAS] at hx; exact (Finset.mem_filter.1 hx).2)
    rw [hS.2.2] at this
    omega
  set C := A.image (fun w => w / 3) with hC
  have hC7 : C.card ≤ 7 := le_trans Finset.card_image_le hA7
  set b := C.sup id + 1 with hb
  obtain ⟨T, hT1, hT2, hT3⟩ : ∃ T, C ⊆ T ∧ T ⊆ C ∪ Finset.Ioc b (b + 7) ∧ T.card = 7 := by
    refine Finset.exists_subsuperset_card_eq Finset.subset_union_left hC7 ?_
    refine le_trans ?_ (Finset.card_le_card Finset.subset_union_right)
    simp
  have hTpos : ∀ x ∈ T, 0 < x := by
    intro x hx
    rcases Finset.mem_union.1 (hT2 hx) with h | h
    · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 h
      obtain ⟨hwS, h3⟩ := Finset.mem_filter.1 hw
      have := hS.2.1 w hwS
      omega
    · have := (Finset.mem_Ioc.1 h).1
      omega
  set v : Fin (6 + 1) → ℤ := fun i => (T.orderEmbOfFin hT3 i : ℤ) with hv
  have hML := h7 6 rfl v (fun i j h => (T.orderEmbOfFin hT3).injective (by
      simpa only [hv, Int.natCast_inj] using h))
    (fun i => by
      have := hTpos _ (Finset.orderEmbOfFin_mem T hT3 i)
      simpa only [hv, Int.natCast_pos] using this)
  obtain ⟨s, hs⟩ := exists_time_of_lt_ML v (c := 1 / 9)
    (lt_of_lt_of_le (by norm_num) hML)
  have hsT : ∀ x ∈ T, 1 / 9 < nd (s * (x : ℝ)) := by
    intro x hx
    have : x ∈ Set.range (T.orderEmbOfFin hT3) := by
      rw [Finset.range_orderEmbOfFin]; exact hx
    obtain ⟨i, hi⟩ := this
    have := hs i
    simpa only [hv, hi, Int.cast_natCast] using this
  -- some shift `j` is good for all speeds prime to 3
  have hj : ∃ j < 3, ∀ w ∈ B, 1 / 9 < nd ((s + (j : ℕ)) / 3 * (w : ℝ)) := by
    by_contra h
    push Not at h
    choose f hfB hf using h
    have hlt3 : B.card < (Finset.range 3).card := by simpa using hlt
    obtain ⟨j, hj, k, hk, hjk, e⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt3
      (f := fun j => if h : j < 3 then f j h else 0) (fun j hj => by
        have hj' : j < 3 := Finset.mem_range.1 hj
        simp only [dif_pos hj']
        exact hfB j hj')
    have hj' : j < 3 := Finset.mem_range.1 hj
    have hk' : k < 3 := Finset.mem_range.1 hk
    simp only [dif_pos hj', dif_pos hk'] at e
    have h1 := hf j hj'
    have h2 := hf k hk'
    rw [← e] at h2
    exact third_shift s (Finset.mem_filter.1 (hfB j hj')).2 hj' hk' hjk h1 h2
  obtain ⟨j, _, hj⟩ := hj
  refine ht ⟨(s + j) / 3, fun w hw => ?_⟩
  rw [delta_seven]
  by_cases h3 : 3 ∣ w
  · have hwC : w / 3 ∈ T := hT1 (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hw, h3⟩))
    obtain ⟨y, hy⟩ := h3
    have e : (s + j) / 3 * (w : ℝ) = s * ((w / 3 : ℕ) : ℝ) + ((j * y : ℤ) : ℝ) := by
      have : w / 3 = y := by omega
      rw [this, hy]; push_cast; ring
    rw [e, nd_add_int]
    exact hsT _ hwC
  · exact hj w (Finset.mem_filter.2 ⟨hw, h3⟩)

/-! ## L5: residues mod 9 -/

lemma nd_res (m : ℤ) (j : ℤ) (h1 : j ≤ m % 9) (h2 : m % 9 ≤ 9 - j) :
    (j : ℝ) / 9 ≤ nd ((m : ℝ) / 9) := by
  simpa using le_nd_div 9 (by norm_num) m j (by simpa using h1) (by simpa using h2)

/-- **L5a.** In a tight set without multiples of `9`, every unit class mod `9` is occupied
(written as: for each unit `i` some `w` has `i w ≡ 1`). -/
theorem unit_classes_hit {S : Finset ℕ} (ht : Tight S) (hpos : ∀ w ∈ S, 0 < w)
    (h9 : ∀ w ∈ S, ¬ 9 ∣ w) {i : ℕ} (hi : i = 1 ∨ i = 2 ∨ i = 4 ∨ i = 5 ∨ i = 7 ∨ i = 8) :
    ∃ w ∈ S, (i * w) % 9 = 1 := by
  by_contra h
  push Not at h
  set N : ℕ := S.sup id + 1 with hN
  have hNr : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  refine ht ⟨(i : ℝ) / 9 - 1 / (9 * N), fun w hw => ?_⟩
  have hwN : (w : ℝ) < N := by
    have : w ≤ S.sup id := Finset.le_sup (f := id) hw
    exact_mod_cast (show w < N by omega)
  have hw0 : (0 : ℝ) < w := by exact_mod_cast hpos w hw
  have hres : 2 ≤ (i * w) % 9 := by
    have h1 := h w hw
    have h2 := h9 w hw
    have h0 : (i * w) % 9 ≠ 0 := by
      intro h0
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    omega
  set k := (i * w) / 9 with hk
  set r := (i * w) % 9 with hr
  have hr9 : r < 9 := Nat.mod_lt _ (by norm_num)
  have hiw : (i : ℝ) * w = 9 * k + r := by
    exact_mod_cast (Nat.div_add_mod (i * w) 9).symm
  set e : ℝ := (w : ℝ) / (9 * N) with he
  have e0 : 0 < e := by positivity
  have e1 : e < 1 / 9 := by
    rw [he, div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
  have key : ((i : ℝ) / 9 - 1 / (9 * N)) * w = ((r : ℝ) / 9 - e) + ((k : ℤ) : ℝ) := by
    have : ((i : ℝ) / 9 - 1 / (9 * N)) * w = (i : ℝ) * w / 9 - e := by rw [he]; ring
    rw [this, hiw]; push_cast; ring
  rw [key, nd_add_int, delta_seven]
  have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast hres
  have hr8 : (r : ℝ) ≤ 8 := by exact_mod_cast (show r ≤ 8 by omega)
  set x : ℝ := (r : ℝ) / 9 - e with hx
  have x1 : 1 / 9 < x := by rw [hx]; linarith
  have x2 : x < 8 / 9 := by rw [hx]; linarith
  have hfl : Int.fract x = x := Int.fract_eq_self.2 ⟨by linarith, by linarith⟩
  unfold nd
  rw [abs_sub_round_eq_min, hfl]
  exact lt_min x1 (by linarith)

/-- **L5b.** A tight 8-set without multiples of `9` has a unit pair `±r` hit once each. -/
theorem one_one_pair {S : Finset ℕ} (hS : PrimSet 7 S) (ht : Tight S)
    (h9 : ∀ w ∈ S, ¬ 9 ∣ w) :
    ∃ a ∈ S, ∃ b ∈ S, ∃ i : ℕ, 0 < i ∧ i < 9 ∧ (i * a) % 9 = 1 ∧ (i * b) % 9 = 8 ∧
      ∀ w ∈ S, w ≠ a → w ≠ b → (i * w) % 9 ≠ 0 ∧ (i * w) % 9 ≠ 1 ∧ (i * w) % 9 ≠ 8 := by
  let F : ℕ → Finset ℕ := fun r => S.filter (fun w => w % 9 = r)
  have hocc : ∀ r, r = 1 ∨ r = 2 ∨ r = 4 ∨ r = 5 ∨ r = 7 ∨ r = 8 → 1 ≤ (F r).card := by
    intro r hr
    obtain ⟨i, hi, hir⟩ : ∃ i, (i = 1 ∨ i = 2 ∨ i = 4 ∨ i = 5 ∨ i = 7 ∨ i = 8) ∧
        ∀ w : ℕ, (i * w) % 9 = 1 → w % 9 = r := by
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨1, by omega, fun w h => by omega⟩
      · exact ⟨5, by omega, fun w h => by omega⟩
      · exact ⟨7, by omega, fun w h => by omega⟩
      · exact ⟨2, by omega, fun w h => by omega⟩
      · exact ⟨4, by omega, fun w h => by omega⟩
      · exact ⟨8, by omega, fun w h => by omega⟩
    obtain ⟨w, hw, h⟩ := unit_classes_hit ht hS.2.1 h9 hi
    exact Finset.card_pos.2 ⟨w, Finset.mem_filter.2 ⟨hw, hir w h⟩⟩
  have h3 : ∃ w ∈ S, w % 3 = 0 := by
    by_contra h
    push Not at h
    refine ht ⟨1 / 3, fun w hw => ?_⟩
    have := h w hw
    have h1 := nd_res (3 * (w : ℤ)) 3 (by omega) (by omega)
    have e : (1 / 3 : ℝ) * w = ((3 * (w : ℤ) : ℤ) : ℝ) / 9 := by push_cast; ring
    rw [e, delta_seven]
    refine lt_of_lt_of_le ?_ h1
    norm_num
  have hsum : (F 1).card + (F 8).card + ((F 2).card + (F 7).card) + ((F 4).card + (F 5).card)
      ≤ 7 := by
    obtain ⟨w0, hw0, h0⟩ := h3
    have d : ∀ r s, r ≠ s → Disjoint (F r) (F s) := by
      intro r s hrs
      rw [Finset.disjoint_left]
      intro x h1 h2
      exact hrs ((Finset.mem_filter.1 h1).2.symm.trans (Finset.mem_filter.1 h2).2)
    have hsub : F 1 ∪ F 8 ∪ (F 2 ∪ F 7) ∪ (F 4 ∪ F 5) ⊆ S.erase w0 := by
      intro x hx
      simp only [F, Finset.mem_union, Finset.mem_filter] at hx
      refine Finset.mem_erase.2 ⟨?_, ?_⟩
      · rintro rfl; omega
      · rcases hx with ((h | h) | (h | h)) | (h | h) <;> exact h.1
    have hc := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hw0, hS.1,
      Finset.card_union_of_disjoint, Finset.card_union_of_disjoint,
      Finset.card_union_of_disjoint (d 1 8 (by norm_num)),
      Finset.card_union_of_disjoint (d 2 7 (by norm_num)),
      Finset.card_union_of_disjoint (d 4 5 (by norm_num))] at hc
    · omega
    all_goals
      simp only [Finset.disjoint_union_left, Finset.disjoint_union_right]
      repeat' apply And.intro
      all_goals exact d _ _ (by norm_num)
  have pick : ∀ r s i : ℕ, 0 < i → i < 9 → (F r).card = 1 → (F s).card = 1 →
      (∀ w : ℕ, w % 9 = r → (i * w) % 9 = 1) → (∀ w : ℕ, w % 9 = s → (i * w) % 9 = 8) →
      (∀ w : ℕ, (i * w) % 9 = 1 → w % 9 = r) → (∀ w : ℕ, (i * w) % 9 = 8 → w % 9 = s) →
      (∀ w : ℕ, (i * w) % 9 = 0 → 9 ∣ w) →
      ∃ a ∈ S, ∃ b ∈ S, ∃ i : ℕ, 0 < i ∧ i < 9 ∧ (i * a) % 9 = 1 ∧ (i * b) % 9 = 8 ∧
        ∀ w ∈ S, w ≠ a → w ≠ b → (i * w) % 9 ≠ 0 ∧ (i * w) % 9 ≠ 1 ∧ (i * w) % 9 ≠ 8 := by
    intro r s i i0 i9 hr hs h1 h2 h3 h4 h5
    obtain ⟨a, ha⟩ := Finset.card_eq_one.1 hr
    obtain ⟨b, hb⟩ := Finset.card_eq_one.1 hs
    have ha' : a ∈ F r := by rw [ha]; exact Finset.mem_singleton_self _
    have hb' : b ∈ F s := by rw [hb]; exact Finset.mem_singleton_self _
    obtain ⟨haS, har⟩ := Finset.mem_filter.1 ha'
    obtain ⟨hbS, hbs⟩ := Finset.mem_filter.1 hb'
    refine ⟨a, haS, b, hbS, i, i0, i9, h1 a har, h2 b hbs, fun w hw hwa hwb => ⟨?_, ?_, ?_⟩⟩
    · exact fun h => h9 w hw (h5 w h)
    · intro h
      have : w ∈ F r := Finset.mem_filter.2 ⟨hw, h3 w h⟩
      rw [ha] at this
      exact hwa (Finset.mem_singleton.1 this)
    · intro h
      have : w ∈ F s := Finset.mem_filter.2 ⟨hw, h4 w h⟩
      rw [hb] at this
      exact hwb (Finset.mem_singleton.1 this)
  have o1 := hocc 1 (by omega)
  have o2 := hocc 2 (by omega)
  have o4 := hocc 4 (by omega)
  have o5 := hocc 5 (by omega)
  have o7 := hocc 7 (by omega)
  have o8 := hocc 8 (by omega)
  have : ((F 1).card = 1 ∧ (F 8).card = 1) ∨ ((F 2).card = 1 ∧ (F 7).card = 1) ∨
      ((F 4).card = 1 ∧ (F 5).card = 1) := by omega
  rcases this with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩
  · exact pick 1 8 1 (by omega) (by omega) h h' (fun w _ => by omega) (fun w _ => by omega) (fun w _ => by omega)
      (fun w _ => by omega) (fun w _ => by omega)
  · exact pick 2 7 5 (by omega) (by omega) h h' (fun w _ => by omega) (fun w _ => by omega) (fun w _ => by omega)
      (fun w _ => by omega) (fun w _ => by omega)
  · exact pick 4 5 7 (by omega) (by omega) h h' (fun w _ => by omega) (fun w _ => by omega) (fun w _ => by omega)
      (fun w _ => by omega) (fun w _ => by omega)

/-! ## L6: Lemma Y2 -/

/-- One-round cover of every `y` within `η` of the speeds `v`, with a time in `(0,1)`. -/
def LocalBox (η : ℝ) (d : ℕ) (v : Fin (d + 1) → ℕ) : Prop :=
  ∀ y : Fin (d + 1) → ℝ, (∀ j, |y j - v j| ≤ η) →
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ ∀ j, delta d ≤ nd (t * y j)

/-- The half of Lemma Y2 with `b ρ_a ≥ a ρ_b`. -/
lemma Y2_side {a b i : ℕ} {η B : ℝ} {v : Fin (7 + 1) → ℕ} {y : Fin (7 + 1) → ℝ}
    (hinj : Function.Injective v) (ja jb : Fin (7 + 1)) (hja : v ja = a) (hjb : v jb = b) (hb1 : 1 ≤ b)
    (hi0 : 0 < i) (hi9 : i < 9)
    (hia : (i * a) % 9 = 1) (hib : (i * b) % 9 = 8)
    (hoth : ∀ j, v j ≠ a → v j ≠ b →
      (i * v j) % 9 ≠ 0 ∧ (i * v j) % 9 ≠ 1 ∧ (i * v j) % 9 ≠ 8)
    (hB : ∀ j, (v j : ℝ) ≤ B) (hbB : (b : ℝ) ≤ B) (hη0 : 0 ≤ η) (hη : η * (8 * (1 + B) + 1) ≤ 1)
    (hy : ∀ j, |y j - v j| ≤ η)
    (hcase : (a : ℝ) * (y jb - b) ≤ b * (y ja - a)) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ ∀ j, delta 7 ≤ nd (t * y j) := by
  have hbr : (1 : ℝ) ≤ b := by exact_mod_cast hb1
  have hB1 : 1 ≤ B := le_trans hbr hbB
  have hηb : η * (8 * ((b : ℝ) + B) + 1) ≤ b := by
    have h1 : 8 * ((b : ℝ) + B) + 1 ≤ b * (8 * (1 + B) + 1) := by nlinarith
    have h2 := mul_le_mul_of_nonneg_left h1 hη0
    have h3 := mul_le_mul_of_nonneg_left hη (show (0 : ℝ) ≤ b by positivity)
    nlinarith
  have hη16 : 17 * η ≤ 1 := by nlinarith
  set θ : ℝ := (i : ℝ) / 9 with hθ
  have θ0 : 0 < θ := by rw [hθ]; have : (0 : ℝ) < i := by exact_mod_cast hi0
                        positivity
  have θ8 : θ ≤ 8 / 9 := by
    have : (i : ℝ) ≤ 8 := by exact_mod_cast (show i ≤ 8 by omega)
    rw [hθ]; linarith
  set ρ : Fin (7 + 1) → ℝ := fun j => y j - v j with hρ
  have hρj : ∀ j, |ρ j| ≤ η := hy
  have hden : (b : ℝ) - η ≤ b + ρ jb := by have := (abs_le.1 (hρj jb)).1; linarith
  have hbη : 0 < (b : ℝ) - η := by linarith
  have hden0 : 0 < (b : ℝ) + ρ jb := lt_of_lt_of_le hbη hden
  set t : ℝ := θ * b / (b + ρ jb) with ht
  have t0 : 0 < t := by rw [ht]; exact div_pos (mul_pos θ0 (by positivity)) hden0
  have t1 : t < 1 := by
    rw [ht, div_lt_one hden0]
    have : θ * b ≤ 8 / 9 * b := mul_le_mul_of_nonneg_right θ8 (by positivity)
    nlinarith
  refine ⟨t, t0, t1, fun j => ?_⟩
  set e : ℝ := θ * (b * ρ j - v j * ρ jb) / (b + ρ jb) with he
  have key : t * y j = θ * v j + e := by
    have hyj : y j = v j + ρ j := by simp [hρ]
    rw [ht, he, hyj]; field_simp; ring
  have eb : |e| ≤ 1 / 9 := by
    have h1 : |(b : ℝ) * ρ j - v j * ρ jb| ≤ (b + B) * η := by
      have a1 : |(b : ℝ) * ρ j| ≤ b * η := by
        rw [abs_mul, Nat.abs_cast]
        exact mul_le_mul_of_nonneg_left (hρj j) (by positivity)
      have a2 : |(v j : ℝ) * ρ jb| ≤ B * η := by
        rw [abs_mul, Nat.abs_cast]
        exact mul_le_mul (hB j) (hρj jb) (abs_nonneg _) (by linarith)
      have := abs_sub ((b : ℝ) * ρ j) (v j * ρ jb)
      nlinarith
    rw [he, abs_div, abs_mul, abs_of_pos θ0, abs_of_pos hden0, div_le_iff₀ hden0]
    have h2 := mul_le_mul θ8 h1 (abs_nonneg _) (by norm_num)
    nlinarith
  obtain ⟨e1, e2⟩ := abs_le.1 eb
  have hθv : θ * v j = (((i * v j) % 9 : ℕ) : ℝ) / 9 + ((((i * v j) / 9 : ℕ) : ℤ) : ℝ) := by
    have h : (i : ℝ) * v j = 9 * (((i * v j) / 9 : ℕ) : ℝ) + (((i * v j) % 9 : ℕ) : ℝ) := by
      exact_mod_cast (Nat.div_add_mod (i * v j) 9).symm
    rw [hθ, div_mul_eq_mul_div, h, Int.cast_natCast]; ring
  set r := (i * v j) % 9 with hr
  have hr9 : r < 9 := Nat.mod_lt _ (by norm_num)
  have e3 : t * y j = ((r : ℝ) / 9 + e) + ((((i * v j) / 9 : ℕ) : ℤ) : ℝ) := by
    rw [key, hθv]; ring
  rw [e3, nd_add_int, delta_seven]
  set x : ℝ := (r : ℝ) / 9 + e with hx
  have fin : 1 / 9 ≤ x → x ≤ 8 / 9 → 1 / 9 ≤ nd x := by
    intro x1 x2
    have hfl : Int.fract x = x := Int.fract_eq_self.2 ⟨by linarith, by linarith⟩
    unfold nd
    rw [abs_sub_round_eq_min, hfl]
    exact le_min x1 (by linarith)
  by_cases hjb' : j = jb
  · -- runner at `-1/9`, no error
    have hr8 : r = 8 := by rw [hr, hjb', hjb]; exact hib
    have : e = 0 := by rw [he, hjb', hjb]; ring
    have x8 : x = 8 / 9 := by rw [hx, this, hr8]; norm_num
    exact fin (by rw [x8]; norm_num) (by rw [x8])
  · by_cases hja' : j = ja
    · have hr1 : r = 1 := by rw [hr, hja', hja]; exact hia
      have e0 : 0 ≤ e := by
        rw [he, hja', hja]
        refine div_nonneg (mul_nonneg θ0.le ?_) hden0.le
        have h1 : ρ ja = y ja - a := by simp only [hρ, hja]
        have h2 : ρ jb = y jb - b := by simp only [hρ, hjb]
        rw [h1, h2]; linarith
      have r1 : (r : ℝ) = 1 := by exact_mod_cast hr1
      exact fin (by rw [hx, r1]; linarith) (by rw [hx, r1]; linarith)
    · obtain ⟨h0, h1, h8⟩ := hoth j (fun h => hja' (hinj (h.trans hja.symm)))
        (fun h => hjb' (hinj (h.trans hjb.symm)))
      have r2 : (2 : ℝ) ≤ r := by exact_mod_cast (show 2 ≤ r by omega)
      have r7 : (r : ℝ) ≤ 7 := by exact_mod_cast (show r ≤ 7 by omega)
      exact fin (by rw [hx]; linarith) (by rw [hx]; linarith)

/-- **L6 (Lemma Y2).** Local cover at a unit pair hit once each. Tightness is used only to
find the pair. -/
theorem localBox_of_pair {v : Fin (7 + 1) → ℕ} (hinj : Function.Injective v)
    (hS : PrimSet 7 (Finset.univ.image v)) (ht : Tight (Finset.univ.image v))
    (h9 : ∀ w ∈ Finset.univ.image v, ¬ 9 ∣ w) {η B : ℝ} (hB : ∀ j, (v j : ℝ) ≤ B)
    (hη0 : 0 ≤ η) (hη : η * (8 * (1 + B) + 1) ≤ 1) : LocalBox η 7 v := by
  intro y hy
  obtain ⟨a, ha, b, hb, i, hi0, hi9, hia, hib, hoth⟩ := one_one_pair hS ht h9
  obtain ⟨ja, _, hja⟩ := Finset.mem_image.1 ha
  obtain ⟨jb, _, hjb⟩ := Finset.mem_image.1 hb
  have hmem : ∀ j, v j ∈ Finset.univ.image v :=
    fun j => Finset.mem_image_of_mem _ (Finset.mem_univ j)
  have ha1 : 1 ≤ a := hS.2.1 a ha
  have hb1 : 1 ≤ b := hS.2.1 b hb
  rcases le_total ((a : ℝ) * (y jb - b)) (b * (y ja - a)) with h | h
  · exact Y2_side hinj ja jb hja hjb hb1 hi0 hi9 hia hib (fun j => hoth _ (hmem j)) hB
      (hjb ▸ hB jb) hη0 hη hy h
  · have flip : ∀ w : ℕ, (9 - i) * w + i * w = 9 * w := fun w => by
      rw [← Nat.add_mul, Nat.sub_add_cancel hi9.le]
    refine Y2_side (i := 9 - i) hinj jb ja hjb hja ha1 (by omega) (by omega)
      (by have := flip b; omega) (by have := flip a; omega) (fun j hjb' hja' => ?_) hB
      (hja ▸ hB ja) hη0 hη hy h
    have := hoth _ (hmem j) hja' hjb'
    have := flip (v j)
    omega

/-! ## L7: Theorem X with a local box -/

/-- **L7.** If every primitive tight 8-set has a local box of radius `1/M`, then `M^7` rounds
suffice. Needs `LRC 7` (for the tilt of the other sets). -/
theorem theoremX_local (h7 : Sext6.LRC 7)
    (hbox : ∀ v : Fin (7 + 1) → ℕ, Function.Injective v → PrimSet 7 (Finset.univ.image v) →
      Tight (Finset.univ.image v) → LocalBox (1 / (M : ℝ)) 7 v)
    (z : Fin 7 → ℝ) (hz : ∀ i, 1 ≤ z i) : Covered (M ^ 7) (delta 7) z := by
  have hM : 0 < M := M_pos
  have hη : (0 : ℝ) < 1 / (M : ℝ) := by positivity
  obtain ⟨q, q0, qM, hq⟩ := LRSpectrumFull.exists_simultaneous_abs_mul_sub_round_lt z hM
  have hp : ∀ i, q ≤ round (z i * q) := by
    intro i
    rw [round_eq, Int.le_floor]
    have h1 : (q : ℝ) ≤ z i * q :=
      le_mul_of_one_le_left (by exact_mod_cast q0.le) (hz i)
    linarith
  set qn : ℕ := q.toNat with hqn
  have hqn0 : 0 < qn := by omega
  have hqq : (qn : ℤ) = q := by omega
  set P : Fin (7 + 1) → ℕ := Fin.cons qn (fun i => (round (z i * q)).toNat) with hP
  have hP0 : P 0 = qn := by simp [hP]
  have hPs : ∀ i : Fin 7, (P i.succ : ℤ) = round (z i * q) := by
    intro i; simp only [hP, Fin.cons_succ]
    have := hp i; omega
  have hPmin : ∀ j, qn ≤ P j := by
    intro j
    induction j using Fin.cases with
    | zero => rw [hP0]
    | succ i => have h1 := hPs i; have h2 := hp i; omega
  set c : ℕ := Finset.univ.gcd P with hc
  have hcP : ∀ j, c ∣ P j := fun j => Finset.gcd_dvd (Finset.mem_univ j)
  have hc0 : 0 < c := Nat.pos_of_dvd_of_pos (hcP 0) (hP0 ▸ hqn0)
  set V : Fin (7 + 1) → ℕ := fun j => P j / c with hV
  have hVc : ∀ j, V j * c = P j := fun j => Nat.div_mul_cancel (hcP j)
  have hVmin : ∀ j, V 0 ≤ V j := fun j =>
    Nat.div_le_div_right (by rw [hP0]; exact hPmin j)
  have hV0 : 0 < V 0 := by
    rcases Nat.eq_zero_or_pos (V 0) with h | h
    · have := hVc 0; rw [h, hP0] at this; omega
    · exact h
  set S : Finset ℕ := Finset.univ.image V with hS
  have hSmem : ∀ j, V j ∈ S := fun j => Finset.mem_image_of_mem _ (Finset.mem_univ j)
  have hSpos : ∀ x ∈ S, 0 < x := by
    intro x hx
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hx
    exact lt_of_lt_of_le hV0 (hVmin j)
  have hSgcd : S.gcd id = 1 := by
    have h1 : c * S.gcd id ∣ c := by
      nth_rewrite 2 [hc]
      refine Finset.dvd_gcd (fun j _ => ?_)
      rw [← hVc j, mul_comm (V j)]
      exact mul_dvd_mul_left c (Finset.gcd_dvd (f := id) (hSmem j))
    have h2 : S.gcd id ∣ 1 := Nat.dvd_of_mul_dvd_mul_left hc0 (by simpa using h1)
    exact Nat.dvd_one.1 h2
  have hScard : S.card ≤ 7 + 1 := by
    simpa using Finset.card_image_le (s := Finset.univ) (f := V)
  have hρ : ∀ i, |z i * q - round (z i * q)| ≤ 1 / (M : ℝ) := fun i => (hq i).le
  have hz0 : ∀ i, 0 ≤ z i := fun i => le_trans zero_le_one (hz i)
  have hc0' : (0 : ℝ) < c := by exact_mod_cast hc0
  have hc1 : (1 : ℝ) ≤ c := by exact_mod_cast hc0
  have e0 : (V 0 : ℝ) * c = q := by
    have h : V 0 * c = qn := by rw [hVc, hP0]
    have h' : (V 0 : ℤ) * c = q := by rw [← hqq]; exact_mod_cast h
    exact_mod_cast h'
  have ei : ∀ i : Fin 7, (V i.succ : ℝ) * c = round (z i * q) := by
    intro i
    have h' : (V i.succ : ℤ) * c = round (z i * q) := by
      rw [← hPs i]; exact_mod_cast hVc i.succ
    exact_mod_cast h'
  have hV0M : (V 0 : ℝ) ≤ ((M ^ 7 : ℕ) : ℝ) := by
    have hV0q : V 0 ≤ qn := by
      have : V 0 = qn / c := by simp only [hV, hP0]
      rw [this]; exact Nat.div_le_self _ _
    have : V 0 ≤ M ^ 7 := le_trans hV0q (by
      have : (qn : ℤ) ≤ ((M ^ 7 : ℕ) : ℤ) := by rw [hqq]; exact_mod_cast qM
      exact_mod_cast this)
    exact_mod_cast this
  by_cases hcase : Function.Injective V ∧ Tight S
  · obtain ⟨hinj, hT⟩ := hcase
    have hcard : S.card = 7 + 1 := by
      rw [hS, Finset.card_image_of_injective _ hinj]; simp
    have hLB := hbox V hinj ⟨hcard, hSpos, hSgcd⟩ hT
    set y : Fin (7 + 1) → ℝ := fun j => (Fin.cons (1 : ℝ) z : Fin (7 + 1) → ℝ) j * V 0 with hy
    have hy0 : y 0 = V 0 := by simp [hy]
    have hys : ∀ i : Fin 7, y i.succ = z i * V 0 := fun i => by simp [hy]
    obtain ⟨t, t0, t1, ht⟩ := hLB y (fun j => by
      induction j using Fin.cases with
      | zero => rw [hy0, sub_self, abs_zero]; exact hη.le
      | succ i =>
        rw [hys]
        have key : (z i * V 0 - V i.succ) * c = z i * q - round (z i * q) := by
          rw [← ei, ← e0]; ring
        refine le_trans (le_mul_of_one_le_right (abs_nonneg _) hc1) ?_
        have := hρ i
        rwa [← key, abs_mul, abs_of_pos hc0'] at this)
    refine covered_of_time hz0 (t := t * V 0) (mul_nonneg t0.le (Nat.cast_nonneg _)) ?_ ?_
      (fun i => ?_)
    · exact le_trans (mul_le_of_le_one_left (Nat.cast_nonneg _) t1.le) hV0M
    · have := ht 0; rwa [hy0] at this
    · have := ht i.succ
      rw [hys] at this
      have e : t * V 0 * z i = t * (z i * V 0) := by ring
      rwa [e]
  · obtain ⟨T, hST, hT, hnt⟩ : ∃ T, S ⊆ T ∧ PrimSet 7 T ∧ ¬ Tight T := by
      by_cases hcd : S.card = 7 + 1
      · have hinj : Function.Injective V := by
          have : Set.InjOn V (Finset.univ : Finset (Fin (7 + 1))) :=
            Finset.card_image_iff.1 (by rw [← hS, hcd]; simp)
          intro a b hab
          exact this (by simp) (by simp) hab
        exact ⟨S, subset_rfl, ⟨hcd, hSpos, hSgcd⟩, fun h => hcase ⟨hinj, h⟩⟩
      · set b := max (S.sup id) (36 ^ 7) + 1 with hb
        have hbS' : b ∉ S := by
          intro h
          have : b ≤ S.sup id := Finset.le_sup (f := id) h
          omega
        have h1 : (insert b S).card ≤ 7 + 1 := by
          rw [Finset.card_insert_of_notMem hbS']; omega
        have h2 : insert b S ⊆ insert b S ∪ Finset.Ioc b (b + (7 + 1)) := Finset.subset_union_left
        have h3 : 7 + 1 ≤ (insert b S ∪ Finset.Ioc b (b + (7 + 1))).card := by
          refine le_trans ?_ (Finset.card_le_card Finset.subset_union_right)
          simp
        obtain ⟨T, hT1, hT2, hT3⟩ := Finset.exists_subsuperset_card_eq h2 h1 h3
        have hST : S ⊆ T := (Finset.subset_insert _ _).trans hT1
        have hTP : PrimSet 7 T := by
          refine ⟨hT3, ?_, ?_⟩
          · intro x hx
            rcases Finset.mem_union.1 (hT2 hx) with h | h
            · rcases Finset.mem_insert.1 h with rfl | h
              · omega
              · exact hSpos x h
            · have := (Finset.mem_Ioc.1 h).1; omega
          · exact Nat.dvd_one.1 (hSgcd ▸ Finset.gcd_mono hST)
        refine ⟨T, hST, hTP, fun h => ?_⟩
        have hbT : b ∈ T := hT1 (Finset.mem_insert_self _ _)
        have := tight_bound hTP h7 h b hbT
        omega
    obtain ⟨t, t0, t2, ht⟩ := tilt_of_nontight h7 hT hnt
    set l : ℝ := t * V 0 with hl
    have l0 : 0 ≤ l := mul_nonneg t0.le (Nat.cast_nonneg _)
    have lN : l ≤ ((M ^ 7 : ℕ) : ℝ) :=
      le_trans (mul_le_of_le_one_left (Nat.cast_nonneg _) (by linarith)) hV0M
    have htη : 0 ≤ 1 / (M : ℝ) * t := mul_nonneg hη.le t0.le
    refine covered_of_time hz0 l0 lN ?_ (fun i => ?_)
    · have := ht (V 0) (hST (hSmem 0))
      linarith
    · have h1 := ht (V i.succ) (hST (hSmem i.succ))
      have key : (l * z i - t * V i.succ) * c = t * (z i * q - round (z i * q)) := by
        rw [← ei, ← e0, hl]; ring
      have h2 : |l * z i - t * V i.succ| ≤ t * (1 / (M : ℝ)) := by
        have h3 : |l * z i - t * V i.succ| * c ≤ t * (1 / (M : ℝ)) := by
          have : |(l * z i - t * V i.succ) * c| ≤ t * (1 / (M : ℝ)) := by
            rw [key, abs_mul, abs_of_pos t0]
            exact mul_le_mul_of_nonneg_left (hρ i) t0.le
          rwa [abs_mul, abs_of_pos hc0'] at this
        exact le_trans (le_mul_of_one_le_right (abs_nonneg _) hc1) h3
      have h4 := nd_le_add (l * z i) (t * V i.succ)
      have h5 := nd_le_abs (l * z i - t * V i.succ)
      have : t * (1 / (M : ℝ)) = 1 / (M : ℝ) * t := mul_comm _ _
      linarith

/-! ## L8 -/

/-- **L8 (conditional on `LRC 7` and `X9`).** `N_7 ≤ (9·72^7)^7`. -/
theorem riffordN_seven_le_of_X9 (h7 : Sext6.LRC 7) (h9 : X9) :
    riffordN 7 ≤ (((9 * 72 ^ 7) ^ 7 : ℕ) : ℕ∞) := by
  change riffordN 7 ≤ ((M ^ 7 : ℕ) : ℕ∞)
  have h1 : 1 ≤ M ^ 7 := pow_pos M_pos 7
  refine sInf_le ⟨M ^ 7, ⟨h1, fun z hz => theoremX_local h7 (fun v hinj hP ht => ?_) z hz⟩, rfl⟩
  refine localBox_of_pair hinj hP ht (h9 _ hP ht) (B := 36 ^ 7) (fun j => ?_) (by positivity) ?_
  · exact_mod_cast tight_bound hP h7 ht _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
  · have hMr : (M : ℝ) = 9 * 72 ^ 7 := by unfold M; push_cast; ring
    rw [hMr, div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]
    norm_num

theorem riffordN_seven_lt_top_of_X9 (h7 : Sext6.LRC 7) (h9 : X9) : riffordN 7 < ⊤ :=
  lt_of_le_of_lt (riffordN_seven_le_of_X9 h7 h9) (ENat.coe_lt_top _)

/-! ## Controls -/

/-- `{1,…,8}` is tight: the class `Tight ∩ PrimSet` is not empty. -/
theorem control_consec8_tight : PrimSet 7 consec8 ∧ Tight consec8 := by
  refine ⟨⟨by decide, by unfold consec8; decide, by decide⟩, ?_⟩
  rintro ⟨t, ht⟩
  obtain ⟨k, k0, k8, hk⟩ := Real.exists_nat_abs_mul_sub_round_le t (n := 8) (by norm_num)
  have hmem : k ∈ consec8 := by
    unfold consec8
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  have h1 := ht k hmem
  have h2 : nd (t * (k : ℝ)) ≤ delta 7 := by
    unfold nd delta
    rw [mul_comm]
    refine le_trans hk (le_of_eq ?_)
    norm_num
  linarith

/-- Negative control: `X9` with the tightness hypothesis dropped is false. -/
theorem control_X9_needs_tight : ¬ ∀ S : Finset ℕ, PrimSet 7 S → ∀ w ∈ S, ¬ 9 ∣ w := by
  intro h
  exact h {1, 2, 3, 4, 5, 6, 7, 9} ⟨by decide, by decide, by decide⟩ 9 (by decide) (dvd_refl 9)

end Delta5.N7

#print axioms Delta5.N7.three_prime_to_three
#print axioms Delta5.N7.theoremX_local
#print axioms Delta5.N7.riffordN_seven_le_of_X9
#print axioms Delta5.N7.control_consec8_tight
#print axioms Delta5.N7.control_X9_needs_tight
