import LRSpectrumFull.Delta5.N7K4.Leaf3

/-!
# N7K4S.CNest: the nested free-top induction with an arbitrary base requirement

`nestedW` is `N7K4.nested` with the base requirement `cR * sumInv z k0 r` replaced by an arbitrary function `B k0`
(here `B k0 = 2δ Σ n_j / z (k0 + j)`, the counted base of Lemma C). The proof is that of `nested`.
-/

open CoveringAtInfinity

namespace Delta5.N7K4

noncomputable def NNw (δ : ℝ) (B : ℕ → ℝ) (z : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, k0 => B k0
  | g + 1, k0 => 2 * δ / z k0 + 2 * NNw δ B z g (k0 + 1)

def CapsW (δ : ℝ) (B : ℕ → ℝ) (z : ℕ → ℝ) (st : Bool) : ℕ → ℕ → Prop
  | 0, _ => True
  | g + 1, k0 => Rel st (NNw δ B z g (k0 + 1)) ((1 - 2 * δ) / z k0) ∧ CapsW δ B z st g (k0 + 1)

theorem NNw_nonneg (δ : ℝ) (B : ℕ → ℝ) (z : ℕ → ℝ) (r K : ℕ) (hδ : 0 ≤ δ)
    (hB : (∀ k, K ≤ k → k < K + r → 0 < z k) → 0 ≤ B K) :
    ∀ g k0, k0 + g = K → (∀ k, k0 ≤ k → k < k0 + g + r → 0 < z k) → 0 ≤ NNw δ B z g k0 := by
  intro g
  induction g with
  | zero =>
    intro k0 hK hz
    simp only [NNw]
    have : k0 = K := by omega
    subst this
    exact hB (fun k h1 h2 => hz k h1 (by omega))
  | succ g ih =>
    intro k0 hK hz
    simp only [NNw]
    have h0 : 0 < z k0 := hz k0 le_rfl (by omega)
    have := ih (k0 + 1) (by omega) (fun k h1 h2 => hz k (by omega) (by omega))
    have : 0 ≤ 2 * δ / z k0 := by positivity
    linarith

/-- the nested induction; the base requirement is used only at the position `K = k0 + g` -/
theorem nestedW (δ : ℝ) (B : ℕ → ℝ) (z : ℕ → ℝ) (st : Bool) (r K : ℕ) (hδ0 : 0 < δ) (hδ1 : 2 * δ < 1)
    (hB : (∀ k, K ≤ k → k < K + r → 0 < z k) → 0 ≤ B K)
    (hbase : ∀ A B', (∀ k, K ≤ k → k < K + r → 0 < z k) → A ≤ B' → Rel st (B K) (B' - A) →
      ∃ t, A ≤ t ∧ t ≤ B' ∧ ∀ k, K ≤ k → k < K + r → Gd δ (t * z k)) :
    ∀ g k0 A B', k0 + g = K → (∀ k, k0 ≤ k → k < k0 + g + r → 0 < z k) → CapsW δ B z st g k0 → A ≤ B' →
      Rel st (NNw δ B z g k0) (B' - A) →
      ∃ t, A ≤ t ∧ t ≤ B' ∧ ∀ k, k0 ≤ k → k < k0 + g + r → Gd δ (t * z k) := by
  intro g
  induction g with
  | zero =>
    intro k0 A B' hK hz _ hAB hrel
    have : k0 = K := by omega
    subst this
    simp only [NNw] at hrel
    obtain ⟨t, h1, h2, h3⟩ := hbase A B' (fun k a b => hz k a (by omega)) hAB hrel
    exact ⟨t, h1, h2, fun k a b => h3 k a (by omega)⟩
  | succ g ih =>
    intro k0 A B' hK hz hcaps hAB hrel
    have h0 : 0 < z k0 := hz k0 le_rfl (by omega)
    have hnn := NNw_nonneg δ B z r K hδ0.le hB g (k0 + 1) (by omega) (fun k h1 h2 => hz k (by omega) (by omega))
    simp only [NNw] at hrel
    have hlen : 2 * δ / z k0 ≤ B' - A := by
      have := hrel.le; linarith
    obtain ⟨a', b', ha1, ha2, hb1, hlen', hgood⟩ := lemA_t hδ0 hδ1 h0 hlen
    obtain ⟨hcap, hcaps'⟩ := hcaps
    have hr1 : Rel st (NNw δ B z g (k0 + 1)) ((B' - A - 2 * δ / z k0) / 2) := Rel.half hrel
    have hr2 : Rel st (NNw δ B z g (k0 + 1)) (b' - a') :=
      (Rel.min hr1 hcap).mono hlen'
    obtain ⟨t, ht1, ht2, ht3⟩ := ih (k0 + 1) a' b' (by omega) (fun k h1 h2 => hz k (by omega) (by omega)) hcaps' ha2 hr2
    refine ⟨t, by linarith, by linarith, ?_⟩
    intro k hk1 hk2
    rcases Nat.eq_or_lt_of_le hk1 with h | h
    · subst h; exact hgood t ht1 ht2
    · exact ht3 k (by omega) (by omega)

end Delta5.N7K4
