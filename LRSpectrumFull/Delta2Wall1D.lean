/-
# The one-parameter wall lemma: gap maximizers are rational with active-pair denominator

At a maximizer `s` of `gap v` (attained, `exists_gap_eq_ML`), a two-sided perturbation argument
forces two **active runners of opposite phase**:

* if every active runner had rising phase (`fract(vᵢs) = M`), a small right-shift would strictly
  increase every runner's distance (actives rise linearly, inactives have slack by Lipschitz),
  contradicting maximality — so some active has falling phase `fract(vⱼs) = 1 − M`;
* symmetrically, some active has rising phase `fract(vᵢs) = M`.

Adding the two phase equations gives `(vᵢ + vⱼ)·s ∈ ℤ`: **every maximizer of the loneliness is a
rational number whose denominator divides an active-pair sum** `vᵢ + vⱼ`. This is the discrete
skeleton of the alignment problem — it pins the far windows of any configuration at explicit
small-denominator rationals, the gateway structure for the moderate regime. The proof is fully
elementary: attainment + the Lipschitz bound + `Int.fract` arithmetic; general `n`.
-/
import LRSpectrumFull.Delta2Boundary

namespace LRSpectrumFull

/-- `fract` shifts linearly as long as it stays in `[0,1)`. -/
private theorem fract_shift_add (x δ : ℝ) (h0 : 0 ≤ Int.fract x + δ) (h1 : Int.fract x + δ < 1) :
    Int.fract (x + δ) = Int.fract x + δ := by
  have hkey := Int.fract_sub_intCast (x + δ) ⌊x⌋
  have harg : x + δ - (⌊x⌋ : ℝ) = Int.fract x + δ := by
    unfold Int.fract
    ring
  rw [harg] at hkey
  rw [← hkey]
  exact Int.fract_eq_self.mpr ⟨h0, h1⟩

/-- Rising phase: from `fract x + δ ≤ 1/2`, a right-shift moves the distance up linearly. -/
private theorem nid_add_of_fract (x δ : ℝ) (hδ : 0 ≤ δ) (hf : Int.fract x + δ ≤ 1 / 2) :
    nearestIntDist (x + δ) = Int.fract x + δ := by
  have hfr : Int.fract (x + δ) = Int.fract x + δ :=
    fract_shift_add x δ (by linarith [Int.fract_nonneg x]) (by linarith)
  unfold nearestIntDist
  rw [hfr]
  exact min_eq_left (by linarith)

/-- Falling phase: from `1/2 ≤ fract x − δ`, a left-shift moves the distance up linearly. -/
private theorem nid_sub_of_fract (x δ : ℝ) (hδ : 0 ≤ δ) (hf : 1 / 2 ≤ Int.fract x - δ) :
    nearestIntDist (x - δ) = 1 - Int.fract x + δ := by
  have hfr : Int.fract (x - δ) = Int.fract x - δ := by
    have h := fract_shift_add x (-δ) (by linarith) (by linarith [Int.fract_lt_one x])
    simpa [sub_eq_add_neg] using h
  unfold nearestIntDist
  rw [hfr, min_eq_right (by linarith)]
  ring

/-- **The wall lemma.** Some maximizer of the gap carries two active runners of opposite phase:
`fract(vᵢs) = ML v` and `fract(vⱼs) = 1 − ML v` (possibly `i = j` when `ML v = 1/2`). -/
theorem exists_wall_maximizer {k : ℕ} (v : Fin (k + 1) → ℤ) (hv : ∀ i, 0 < v i) :
    ∃ s ∈ Set.Icc (0 : ℝ) 1, gap v s = ML v ∧
      ∃ i j : Fin (k + 1),
        Int.fract ((v i : ℝ) * s) = ML v ∧ Int.fract ((v j : ℝ) * s) = 1 - ML v := by
  obtain ⟨s, hmem, hs⟩ := exists_gap_eq_ML v
  set M := ML v with hMdef
  have hM2 : M ≤ 1 / 2 := by
    rw [← hs]
    exact gap_le_half v s
  have hle : ∀ t, gap v t ≤ M := fun t => le_csSup (bddAbove_range_gap v) ⟨t, rfl⟩
  have hMle : ∀ i, M ≤ nearestIntDist ((v i : ℝ) * s) := by
    intro i
    rw [← hs]
    exact gap_le v s i
  have hdich : ∀ i, nearestIntDist ((v i : ℝ) * s) = M →
      Int.fract ((v i : ℝ) * s) = M ∨ Int.fract ((v i : ℝ) * s) = 1 - M := by
    intro i hi
    have hmin : min (Int.fract ((v i : ℝ) * s)) (1 - Int.fract ((v i : ℝ) * s)) = M := hi
    rcases min_eq_iff.mp hmin with ⟨h, _⟩ | ⟨h, _⟩
    · exact Or.inl h
    · exact Or.inr (by linarith)
  -- right-blocker: some active runner has falling phase
  have hright : ∃ j, Int.fract ((v j : ℝ) * s) = 1 - M := by
    by_contra hno
    push Not at hno
    have hbound : ∀ i, ∃ b : ℝ, 0 < b ∧ ∀ ε : ℝ, 0 < ε → ε < b →
        M < nearestIntDist ((v i : ℝ) * (s + ε)) := by
      intro i
      have hviR : (0 : ℝ) < (v i : ℝ) := by exact_mod_cast hv i
      rcases eq_or_lt_of_le (hMle i) with heq | hlt
      · -- active with rising phase
        have hfr : Int.fract ((v i : ℝ) * s) = M := by
          rcases hdich i heq.symm with h | h
          · exact h
          · exact absurd h (hno i)
        have hMhalf : M < 1 / 2 := by
          rcases lt_or_eq_of_le hM2 with h | h
          · exact h
          · exact absurd (by rw [hfr, h]; norm_num) (hno i)
        refine ⟨(1 / 2 - M) / (v i : ℝ), div_pos (by linarith) hviR, fun ε hε hεb => ?_⟩
        have hprod : (v i : ℝ) * ε < 1 / 2 - M := by
          have h' : ε * (v i : ℝ) < 1 / 2 - M := (lt_div_iff₀ hviR).mp hεb
          linarith [mul_comm ε ((v i : ℤ) : ℝ)]
        have hfe : Int.fract ((v i : ℝ) * s) + (v i : ℝ) * ε ≤ 1 / 2 := by
          rw [hfr]; linarith
        have hrise := nid_add_of_fract ((v i : ℝ) * s) ((v i : ℝ) * ε)
          (mul_pos hviR hε).le hfe
        rw [show (v i : ℝ) * (s + ε) = (v i : ℝ) * s + (v i : ℝ) * ε from by ring, hrise, hfr]
        have := mul_pos hviR hε
        linarith
      · -- inactive: Lipschitz slack
        refine ⟨(nearestIntDist ((v i : ℝ) * s) - M) / (v i : ℝ),
          div_pos (by linarith) hviR, fun ε hε hεb => ?_⟩
        have hprod : ε * (v i : ℝ) < nearestIntDist ((v i : ℝ) * s) - M :=
          (lt_div_iff₀ hviR).mp hεb
        have hlip := nearestIntDist_lipschitz ((v i : ℝ) * s) ((v i : ℝ) * (s + ε))
        have hd : |(v i : ℝ) * s - (v i : ℝ) * (s + ε)| = (v i : ℝ) * ε := by
          rw [show (v i : ℝ) * s - (v i : ℝ) * (s + ε) = -((v i : ℝ) * ε) from by ring,
            abs_neg, abs_of_pos (mul_pos hviR hε)]
        rw [hd] at hlip
        have h4 := (abs_le.mp hlip).2
        have hcm : ε * (v i : ℝ) = (v i : ℝ) * ε := mul_comm _ _
        linarith
    choose b hb0 hb using hbound
    have hinfpos : 0 < Finset.univ.inf' Finset.univ_nonempty b := by
      rw [Finset.lt_inf'_iff]
      intro i _
      exact hb0 i
    set ε := Finset.univ.inf' Finset.univ_nonempty b / 2 with hεdef
    have hεpos : 0 < ε := by positivity
    have hεlt : ∀ i, ε < b i := fun i =>
      lt_of_lt_of_le (by rw [hεdef]; linarith)
        (Finset.inf'_le b (Finset.mem_univ i))
    have hgt : M < gap v (s + ε) := by
      unfold gap
      rw [Finset.lt_inf'_iff]
      intro i _
      exact hb i ε hεpos (hεlt i)
    exact absurd (hle (s + ε)) (not_le.mpr hgt)
  -- left-blocker: some active runner has rising phase
  have hleft : ∃ i, Int.fract ((v i : ℝ) * s) = M := by
    by_contra hno
    push Not at hno
    have hbound : ∀ i, ∃ b : ℝ, 0 < b ∧ ∀ ε : ℝ, 0 < ε → ε < b →
        M < nearestIntDist ((v i : ℝ) * (s - ε)) := by
      intro i
      have hviR : (0 : ℝ) < (v i : ℝ) := by exact_mod_cast hv i
      rcases eq_or_lt_of_le (hMle i) with heq | hlt
      · -- active with falling phase
        have hfr : Int.fract ((v i : ℝ) * s) = 1 - M := by
          rcases hdich i heq.symm with h | h
          · exact absurd h (hno i)
          · exact h
        have hMhalf : M < 1 / 2 := by
          rcases lt_or_eq_of_le hM2 with h | h
          · exact h
          · exact absurd (by rw [hfr, h]; norm_num) (hno i)
        refine ⟨(1 / 2 - M) / (v i : ℝ), div_pos (by linarith) hviR, fun ε hε hεb => ?_⟩
        have hprod : (v i : ℝ) * ε < 1 / 2 - M := by
          have h' : ε * (v i : ℝ) < 1 / 2 - M := (lt_div_iff₀ hviR).mp hεb
          linarith [mul_comm ε ((v i : ℤ) : ℝ)]
        have hfe : 1 / 2 ≤ Int.fract ((v i : ℝ) * s) - (v i : ℝ) * ε := by
          rw [hfr]; linarith
        have hfall := nid_sub_of_fract ((v i : ℝ) * s) ((v i : ℝ) * ε)
          (mul_pos hviR hε).le hfe
        rw [show (v i : ℝ) * (s - ε) = (v i : ℝ) * s - (v i : ℝ) * ε from by ring, hfall, hfr]
        have := mul_pos hviR hε
        linarith
      · -- inactive: Lipschitz slack
        refine ⟨(nearestIntDist ((v i : ℝ) * s) - M) / (v i : ℝ),
          div_pos (by linarith) hviR, fun ε hε hεb => ?_⟩
        have hprod : ε * (v i : ℝ) < nearestIntDist ((v i : ℝ) * s) - M :=
          (lt_div_iff₀ hviR).mp hεb
        have hlip := nearestIntDist_lipschitz ((v i : ℝ) * s) ((v i : ℝ) * (s - ε))
        have hd : |(v i : ℝ) * s - (v i : ℝ) * (s - ε)| = (v i : ℝ) * ε := by
          rw [show (v i : ℝ) * s - (v i : ℝ) * (s - ε) = (v i : ℝ) * ε from by ring,
            abs_of_pos (mul_pos hviR hε)]
        rw [hd] at hlip
        have h4 := (abs_le.mp hlip).2
        have hcm : ε * (v i : ℝ) = (v i : ℝ) * ε := mul_comm _ _
        linarith
    choose b hb0 hb using hbound
    have hinfpos : 0 < Finset.univ.inf' Finset.univ_nonempty b := by
      rw [Finset.lt_inf'_iff]
      intro i _
      exact hb0 i
    set ε := Finset.univ.inf' Finset.univ_nonempty b / 2 with hεdef
    have hεpos : 0 < ε := by positivity
    have hεlt : ∀ i, ε < b i := fun i =>
      lt_of_lt_of_le (by rw [hεdef]; linarith)
        (Finset.inf'_le b (Finset.mem_univ i))
    have hgt : M < gap v (s - ε) := by
      unfold gap
      rw [Finset.lt_inf'_iff]
      intro i _
      exact hb i ε hεpos (hεlt i)
    exact absurd (hle (s - ε)) (not_le.mpr hgt)
  obtain ⟨i, hi⟩ := hleft
  obtain ⟨j, hj⟩ := hright
  exact ⟨s, hmem, hs, i, j, hi, hj⟩

/-- **Rational maximizer.** Some maximizer `s` of the loneliness satisfies `(vᵢ + vⱼ)·s ∈ ℤ` for a
pair of active runners: the deepest holes of any positive integer configuration sit at rationals
whose denominators divide an active-pair sum. General `n`; the discrete skeleton of the alignment. -/
theorem exists_rational_maximizer {k : ℕ} (v : Fin (k + 1) → ℤ) (hv : ∀ i, 0 < v i) :
    ∃ s ∈ Set.Icc (0 : ℝ) 1, gap v s = ML v ∧
      ∃ (i j : Fin (k + 1)) (m : ℤ), ((v i + v j : ℤ) : ℝ) * s = (m : ℝ) := by
  obtain ⟨s, hmem, hs, i, j, hi, hj⟩ := exists_wall_maximizer v hv
  refine ⟨s, hmem, hs, i, j, ⌊(v i : ℝ) * s⌋ + ⌊(v j : ℝ) * s⌋ + 1, ?_⟩
  have hxi := Int.floor_add_fract ((v i : ℝ) * s)
  have hxj := Int.floor_add_fract ((v j : ℝ) * s)
  rw [hi] at hxi
  rw [hj] at hxj
  push_cast
  linear_combination -hxi - hxj

-- axiom audit
#print axioms exists_wall_maximizer
#print axioms exists_rational_maximizer

end LRSpectrumFull
