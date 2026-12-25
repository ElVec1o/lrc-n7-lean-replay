import Mathlib
import LRSpectrumFull.Delta5.Packed.S7C

/-!
# Packed.S7D: assembling a slice from the checked pieces
-/

namespace Delta5.Packed
open Delta5.N7K4 (Valid Hit)

/-- decidable form of `InvM` (finitely many lanes) -/
def invB (M : ℕ) : Bool :=
  Nat.blt M (BB ^ 64) && (List.range 64).all (fun l => Nat.ble (ln M l) INF)

theorem invB_sound (M : ℕ) (h : invB M = true) : InvM M := by
  unfold invB at h
  simp only [Bool.and_eq_true, Nat.blt_eq, List.all_eq_true, List.mem_range, Nat.ble_eq] at h
  refine ⟨h.1, fun l => ?_⟩
  by_cases hl : l < 64
  · exact h.2 l hl
  · have : ln M l = 0 := by
      unfold ln
      have hBB : BB ^ 64 ≤ BB ^ l := Nat.pow_le_pow_right (by decide +kernel) (by omega)
      rw [Nat.div_eq_of_lt (lt_of_lt_of_le h.1 hBB)]; simp
    rw [this]; exact Nat.zero_le _

def AllP (D : ℕ) : List (ℕ × ℕ) → Prop
  | [] => True
  | h :: t => SemP D h.1 h.2 ∧ AllP D t

theorem allP_nil (D : ℕ) : AllP D [] := trivial

theorem allP_cons (D : ℕ) (h : ℕ × ℕ) (t : List (ℕ × ℕ)) (a : SemP D h.1 h.2) (b : AllP D t) : AllP D (h :: t) :=
  ⟨a, b⟩

theorem allP_mem (D : ℕ) : ∀ (H : List (ℕ × ℕ)), AllP D H → ∀ h ∈ H, SemP D h.1 h.2 := by
  intro H
  induction H with
  | nil => intro _ h hh; simp at hh
  | cons a t ih =>
    intro hA h hh
    rcases List.mem_cons.1 hh with rfl | hh
    · exact hA.1
    · exact ih hA.2 h hh

/-- a checked piece is semantically sound, given its holes -/
theorem piece_sem (M X code : ℕ) (H : List (ℕ × ℕ)) (hinv : invB M = true)
    (hchk : chkS 9 M X H code = true) (hH : AllP 9 H) : SemP 9 M X :=
  chkS_sem 9 (by norm_num) M X H code (invB_sound M hinv) hchk (allP_mem 9 H hH)

end Delta5.Packed
