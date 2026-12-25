import Mathlib
import LRSpectrumFull.Delta5.Packed.S6A
import LRSpectrumFull.Delta5.Packed.S5K

/-!
# Packed.S6B: weights, `Wl`, and `wsR` as lane sums
-/

namespace Delta5.Packed
open Delta5.N7K4 (lgetN Wl wsR)

theorem lgetN_map2 (L : List ℕ) : ∀ t, lgetN (L.map (fun w => 2 * w)) t = 2 * lgetN L t := by
  induction L with
  | nil => intro t; simp [lgetN]
  | cons w L ih =>
    intro t
    cases t with
    | zero => simp [lgetN]
    | succ t => simp only [List.map_cons, lgetN]; exact ih t

theorem lgetN_replicate (c : ℕ) : ∀ r t, lgetN (List.replicate r c) t = if t < r then c else 0 := by
  intro r
  induction r with
  | zero => intro t; simp [lgetN]
  | succ r ih =>
    intro t
    cases t with
    | zero => simp [List.replicate_succ, lgetN]
    | succ t =>
      simp only [List.replicate_succ, lgetN]
      rw [ih t]
      by_cases h : t < r <;> simp [h]

theorem lgetN_Wl (Kf c : ℕ) : ∀ g r t, lgetN (Wl Kf c g r) t =
    if t < g then 2 ^ (t + 1) * Kf else if t < g + r then 2 ^ g * (2 * c) else 0 := by
  intro g
  induction g with
  | zero =>
    intro r t
    simp only [Delta5.N7K4.Wl, lgetN_replicate]
    by_cases h : t < r <;> simp [h]
  | succ g ih =>
    intro r t
    cases t with
    | zero => simp [Delta5.N7K4.Wl, lgetN]
    | succ t =>
      simp only [Delta5.N7K4.Wl, lgetN]
      rw [lgetN_map2, ih]
      by_cases h1 : t < g
      · have : t + 1 < g + 1 := by omega
        rw [if_pos h1, if_pos this]; ring
      · have h2 : ¬ (t + 1 < g + 1) := by omega
        rw [if_neg h1, if_neg h2]
        by_cases h3 : t < g + r
        · have : t + 1 < g + 1 + r := by omega
          rw [if_pos h3, if_pos this]; ring
        · have : ¬ (t + 1 < g + 1 + r) := by omega
          rw [if_neg h3, if_neg this]

theorem Wl_length' (Kf c : ℕ) : ∀ g r, (Wl Kf c g r).length = g + r := Delta5.N7K4.Wl_length Kf c

theorem lgetN_beyond : ∀ (L : List ℕ) t, L.length ≤ t → lgetN L t = 0 := by
  intro L
  induction L with
  | nil => intro t _; simp [lgetN]
  | cons w L ih =>
    intro t ht
    cases t with
    | zero => simp at ht
    | succ t => simp only [lgetN]; exact ih t (by simpa using ht)

theorem wsR_sum (z : ℕ → ℝ) : ∀ (W : List ℕ) (k0 : ℕ),
    wsR z k0 W = ∑ t ∈ Finset.range W.length, (lgetN W t : ℝ) / z (k0 + t) := by
  intro W
  induction W with
  | nil => intro k0; simp [wsR]
  | cons w W ih =>
    intro k0
    simp only [wsR, List.length_cons]
    rw [Finset.sum_range_succ', ih (k0 + 1)]
    simp only [lgetN, add_zero]
    rw [add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro t _
    rw [show k0 + (t + 1) = k0 + 1 + t by ring]

theorem lgetN_range_map (f : ℕ → ℕ) (n : ℕ) : ∀ j, j < n → lgetN ((List.range n).map f) j = f j := by
  intro j hj
  have hl : ∀ (L : List ℕ) (k : ℕ), lgetN L k = L.getD k 0 := by
    intro L
    induction L with
    | nil => intro k; simp [lgetN]
    | cons w L ih =>
      intro k
      cases k with
      | zero => simp [lgetN]
      | succ k => simp only [lgetN]; rw [ih k]; simp
  rw [hl]
  simp [List.getD_eq_getElem?_getD, hj]

end Delta5.Packed
