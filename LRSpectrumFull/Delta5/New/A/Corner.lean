import LRSpectrumFull.Delta5.New.A.MW
import LRSpectrumFull.Delta5.New.A.Sep

/-!
# New.A.Corner: Theorem CORNER (K6_ROUTE_B/PROOFS.md sec. 4, refereed)

Runners `v 0 ≤ v 1 ≤ … ≤ v 4` (= `v_2..v_6` of U(6;L)), `x = v 0`, `E = v 4 - v 0` (the maximum of the
offsets `e_i = v i - v 0`, because `v` is monotone: referee wording point 2), `θ = E / x`.
Hypotheses `x > 9/7`, `θ < 1/36`, `(7/9 - 1/x) E ≥ 1/9 + 5 θ`. Conclusion: lap `M` (any integer) contains a
time `τ ∈ [M + 1/9, M + 8/9]` with `‖τ v_i‖ ≥ 1/9` for all five runners (the base runner of speed 1 is
good on the lap automatically).

Proof as in the paper, with the connectedness step replaced by one explicit point: if every `s` of
`J' = [M + 1/9, M + 8/9 - 1/x]` had `NoGap` at `g = 2/9 + θ`, then `fract (s0 E) ∈ J_k` (Lemma SEP) and
`s* = (⌊s0 E⌋ + k g)/E ∈ J'` has `fract (s* E) = k g`, an endpoint of `J_k` lying in no `J_k'`.

* `corner_poly`   : hypotheses in the cleared form `x ≤ E (7x - 54)` (= the paper's, times `9x`).
* `corner`        : the paper's form.
* `corner_special`: `E ≥ 1/4`, `x > max(36 E, 18)`.
-/

open CoveringAtInfinity

namespace Delta5.New.A

lemma fin5_le_four (i : Fin 5) : i ≤ 4 := by fin_cases i <;> decide

/-- **Theorem CORNER** (cleared form). -/
theorem corner_poly (v : Fin 5 → ℝ) (hv : Monotone v) (M : ℤ) (hx : 9 / 7 < v 0)
    (hθ : 36 * (v 4 - v 0) < v 0) (hF : v 0 ≤ (v 4 - v 0) * (7 * v 0 - 54)) :
    ∃ τ : ℝ, (M : ℝ) + 1 / 9 ≤ τ ∧ τ ≤ (M : ℝ) + 8 / 9 ∧ ∀ i, 1 / 9 ≤ nd (τ * v i) := by
  have hxpos : 0 < v 0 := by linarith
  have he : ∀ i, 0 ≤ v i - v 0 := fun i => sub_nonneg.2 (hv (Fin.zero_le i))
  have hE : ∀ i, v i - v 0 ≤ v 4 - v 0 := fun i => by linarith [hv (fin5_le_four i)]
  have hE0 := he 4
  have hEpos : 0 < v 4 - v 0 := by
    rcases eq_or_lt_of_le hE0 with h | h
    · rw [← h] at hF; linarith
    · exact h
  set E := v 4 - v 0 with hEdef
  set g := 2 / 9 + E / v 0 with hgdef
  have hθ' : E / v 0 < 1 / 36 := by rw [div_lt_iff₀ hxpos]; linarith
  have hθ0 : 0 ≤ E / v 0 := div_nonneg hE0 hxpos.le
  have hg : 0 < g := by rw [hgdef]; linarith
  have hgn : ((5 : ℕ) - 1 : ℝ) * g < 1 := by push_cast; rw [hgdef]; linarith
  have hinv : 1 / v 0 < 7 / 9 := by rw [div_lt_iff₀ hxpos]; linarith
  have hLam : 1 / 9 + 5 * (E / v 0) ≤ (7 / 9 - 1 / v 0) * E := by
    have e1 : (7 / 9 - 1 / v 0) * E - (1 / 9 + 5 * (E / v 0)) = (E * (7 * v 0 - 54) - v 0) / (9 * v 0) := by
      field_simp; ring
    have : 0 ≤ (E * (7 * v 0 - 54) - v 0) / (9 * v 0) := div_nonneg (by linarith) (by linarith)
    linarith
  -- points at time s
  let P : ℝ → Fin 5 → ℝ := fun s i => s * (v i - v 0)
  have hP0 : ∀ s, P s 0 = 0 := fun s => by simp [P]
  -- some s in J' has an open gap of length g
  have hex : ∃ s, (M : ℝ) + 1 / 9 ≤ s ∧ s ≤ (M : ℝ) + 8 / 9 - 1 / v 0 ∧ ¬ NoGap (P s) g := by
    by_contra hall
    have hall' : ∀ s, (M : ℝ) + 1 / 9 ≤ s → s ≤ (M : ℝ) + 8 / 9 - 1 / v 0 → NoGap (P s) g := by
      intro s h1 h2
      by_contra hn
      exact hall ⟨s, h1, h2, hn⟩
    set s0 : ℝ := (M : ℝ) + 1 / 9 with hs0
    obtain ⟨k, hk1, hk2, hkl, hku⟩ := sep_point (P s0) g hg hgn 0 (hP0 s0)
      (hall' s0 le_rfl (by linarith)) 4 (by decide)
    have hP4 : ∀ s, P s 4 = s * E := fun s => rfl
    rw [hP4] at hkl hku
    have hk4 : (k : ℝ) ≤ 4 := by exact_mod_cast (by omega : k ≤ 4)
    have hk1' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    set β : ℝ := (k : ℝ) * g with hβ
    have hβ1 : β < 1 := by
      have : (k : ℝ) * g ≤ 4 * g := mul_le_mul_of_nonneg_right hk4 hg.le
      rw [hβ]; push_cast at hgn; linarith
    have hβ0 : 0 ≤ β := by rw [hβ]; positivity
    have hfr : Int.fract (s0 * E) = s0 * E - ⌊s0 * E⌋ := rfl
    set sst : ℝ := ((⌊s0 * E⌋ : ℝ) + β) / E with hsst
    have hsE : sst * E = (⌊s0 * E⌋ : ℝ) + β := by rw [hsst]; field_simp
    have hlo : s0 ≤ sst := by
      rw [hsst, le_div_iff₀ hEpos]; linarith
    have hhi : sst ≤ (M : ℝ) + 8 / 9 - 1 / v 0 := by
      rw [hsst, div_le_iff₀ hEpos]
      have e2 : ((M : ℝ) + 8 / 9 - 1 / v 0) * E = s0 * E + (7 / 9 - 1 / v 0) * E := by
        rw [hs0]; ring
      rw [e2]
      have : (5 : ℝ) * g - 1 = 1 / 9 + 5 * (E / v 0) := by rw [hgdef]; ring
      push_cast at hkl
      nlinarith
    obtain ⟨k', hk1', hk2', hkl', hku'⟩ := sep_point (P sst) g hg hgn 0 (hP0 sst)
      (hall' sst (by linarith) hhi) 4 (by decide)
    rw [hP4, hsE] at hkl' hku'
    have hfr2 : Int.fract ((⌊s0 * E⌋ : ℝ) + β) = β := by
      rw [fract_eq_of_mem (k := -⌊s0 * E⌋) (by push_cast; linarith) (by push_cast; linarith)]
      push_cast; ring
    rw [hfr2] at hkl' hku'
    have hkk : (k : ℝ) < k' := by
      by_contra hc; push_neg at hc
      have : (k' : ℝ) * g ≤ (k : ℝ) * g := mul_le_mul_of_nonneg_right hc hg.le
      linarith
    have hkk' : k + 1 ≤ k' := by
      have : k < k' := by exact_mod_cast hkk
      omega
    have hkk'' : (k : ℝ) + 1 ≤ k' := by exact_mod_cast hkk'
    have : ((5 : ℝ) - k' + k) * g ≤ 4 * g := mul_le_mul_of_nonneg_right (by linarith) hg.le
    push_cast at hkl' hgn
    nlinarith
  obtain ⟨s, hs1, hs2, hng⟩ := hex
  have hc : ∃ c : ℝ, ∀ i, ∀ k : ℤ, ¬ (c < P s i + k ∧ P s i + k < c + g) := by
    by_contra hcon
    apply hng
    intro c
    by_contra hc
    exact hcon ⟨c, fun i k hik => hc ⟨i, k, hik⟩⟩
  obtain ⟨c, hc⟩ := hc
  obtain ⟨t, ht1, ht2, ht3⟩ := mw_gap (v 0) s c g E hxpos le_rfl (fun i => v i - v 0) he hE
    (fun i k hk => hc i (-k) ⟨by push_cast; simp only [P]; linarith [hk.1],
      by push_cast; simp only [P]; linarith [hk.2]⟩)
  refine ⟨t, by linarith, by linarith, fun i => ?_⟩
  have e3 : v 0 + (v i - v 0) = v i := by ring
  have := ht3 i
  rwa [e3] at this

/-- **Theorem CORNER** (paper form): `x > 9/7`, `θ = E/x < 1/36`, `(7/9 - 1/x) E ≥ 1/9 + 5 θ`. -/
theorem corner (v : Fin 5 → ℝ) (hv : Monotone v) (M : ℤ) (hx : 9 / 7 < v 0)
    (hθ : (v 4 - v 0) / v 0 < 1 / 36)
    (hL : 1 / 9 + 5 * ((v 4 - v 0) / v 0) ≤ (7 / 9 - 1 / v 0) * (v 4 - v 0)) :
    ∃ τ : ℝ, (M : ℝ) + 1 / 9 ≤ τ ∧ τ ≤ (M : ℝ) + 8 / 9 ∧ ∀ i, 1 / 9 ≤ nd (τ * v i) := by
  have hxpos : 0 < v 0 := by linarith
  refine corner_poly v hv M hx ?_ ?_
  · rw [div_lt_iff₀ hxpos] at hθ; linarith
  · have e1 : (7 / 9 - 1 / v 0) * (v 4 - v 0) - (1 / 9 + 5 * ((v 4 - v 0) / v 0)) =
        ((v 4 - v 0) * (7 * v 0 - 54) - v 0) / (9 * v 0) := by
      field_simp; ring
    have h2 : 0 ≤ ((v 4 - v 0) * (7 * v 0 - 54) - v 0) / (9 * v 0) := by linarith
    have h3 : 0 ≤ (v 4 - v 0) * (7 * v 0 - 54) - v 0 := by
      by_contra hc; push_neg at hc
      have : ((v 4 - v 0) * (7 * v 0 - 54) - v 0) / (9 * v 0) < 0 := div_neg_of_neg_of_pos hc (by linarith)
      linarith
    linarith

/-- **Theorem CORNER, particular case**: `E ≥ 1/4` and `x > max(36 E, 18)`. -/
theorem corner_special (v : Fin 5 → ℝ) (hv : Monotone v) (M : ℤ) (hE : 1 / 4 ≤ v 4 - v 0)
    (h36 : 36 * (v 4 - v 0) < v 0) (h18 : 18 < v 0) :
    ∃ τ : ℝ, (M : ℝ) + 1 / 9 ≤ τ ∧ τ ≤ (M : ℝ) + 8 / 9 ∧ ∀ i, 1 / 9 ≤ nd (τ * v i) :=
  corner_poly v hv M (by linarith) h36 (by nlinarith)

/-- lap-list form: `U(6;{M})` at `v`, hence `U(6;L)` at `v` for every `L ∋ M`. -/
theorem corner_laps (L : List ℤ) (M : ℤ) (hM : M ∈ L) (v : Fin 5 → ℝ) (hv : Monotone v)
    (hx : 9 / 7 < v 0) (hθ : 36 * (v 4 - v 0) < v 0) (hF : v 0 ≤ (v 4 - v 0) * (7 * v 0 - 54)) :
    ∃ M ∈ L, ∃ τ : ℝ, (M : ℝ) + 1 / 9 ≤ τ ∧ τ ≤ (M : ℝ) + 8 / 9 ∧ ∀ i, 1 / 9 ≤ nd (τ * v i) :=
  ⟨M, hM, corner_poly v hv M hx hθ hF⟩

end Delta5.New.A
