import Mathlib.Data.List.Basic

/-!
# Plan.All.Frame: ONE generic certificate walker with pluggable leaf kinds

Design skeleton (LEAN_PLAN_ALL, 2026-12-24). Core-only (no Mathlib analysis), so chunk files that import
an instance of it stay cheap. Trusted base = this file + each leaf kind's `sound` field + each frame's
`split_sound`. The token decoder `next` is UNTRUSTED: soundness holds for any decoder (as for
`Packed.chkV_sem`); decoder correctness (`Packed.expand_encAll`) is functional, not needed for truth.

Token stream: `next c = some (tag, payload, rest)`.
* tag 0       : split the current state by `F.split s payload` into two children, walk left then right.
* tag 1       : hole `payload`: the state must equal `H[payload]` (chunk boundary; discharged by another chunk).
* tag (k + 2) : leaf of kind `L[k]`, accepted iff `(L[k]).check s payload`.
-/

namespace Delta5.Plan.All

/-- A frame: states, their meaning, and a sound splitting rule. -/
structure Frame where
  St : Type
  deq : DecidableEq St
  Sem : St → Prop
  split : St → Nat → Option (St × St)
  split_sound : ∀ s p a b, split s p = some (a, b) → Sem a → Sem b → Sem s

/-- A leaf kind for a frame: a Boolean test with its own soundness theorem. One small module per kind. -/
structure Leaf (F : Frame) where
  check : F.St → Nat → Bool
  sound : ∀ s p, check s p = true → F.Sem s

/-- hole test -/
def holeOK (F : Frame) (H : List F.St) (s : F.St) (p : Nat) : Bool :=
  match H[p]? with
  | some h => @decide (h = s) (F.deq h s)
  | none => false

/-- leaf test -/
def leafOK (F : Frame) (L : List (Leaf F)) (s : F.St) (k p : Nat) : Bool :=
  match L[k]? with
  | some lf => lf.check s p
  | none => false

/-- the walker (fuel `n`); returns the unread rest of the stream -/
def walk (F : Frame) (L : List (Leaf F)) (H : List F.St) (next : Nat → Option (Nat × Nat × Nat)) :
    Nat → F.St → Nat → Option Nat
  | 0, _, _ => none
  | n + 1, s, c =>
    match next c with
    | none => none
    | some (tag, p, c') =>
      match tag with
      | 0 =>
        match F.split s p with
        | none => none
        | some (a, b) =>
          match walk F L H next n a c' with
          | none => none
          | some c'' => walk F L H next n b c''
      | 1 => if holeOK F H s p then some c' else none
      | k + 2 => if leafOK F L s k p then some c' else none

theorem holeOK_sound (F : Frame) (H : List F.St) (s : F.St) (p : Nat) (h : holeOK F H s p = true)
    (hH : ∀ x ∈ H, F.Sem x) : F.Sem s := by
  unfold holeOK at h
  cases hp : H[p]? with
  | none => rw [hp] at h; exact absurd h (by simp)
  | some x =>
    rw [hp] at h
    have hx : x = s := @of_decide_eq_true _ (F.deq x s) h
    subst hx
    exact hH x (List.mem_of_getElem? hp)

theorem leafOK_sound (F : Frame) (L : List (Leaf F)) (s : F.St) (k p : Nat) (h : leafOK F L s k p = true) :
    F.Sem s := by
  unfold leafOK at h
  cases hk : L[k]? with
  | none => rw [hk] at h; exact absurd h (by simp)
  | some lf => rw [hk] at h; exact lf.sound s p h

/-- **Soundness of the generic walker** (any decoder, any fuel). -/
theorem walk_sound (F : Frame) (L : List (Leaf F)) (H : List F.St) (next : Nat → Option (Nat × Nat × Nat))
    (hH : ∀ x ∈ H, F.Sem x) : ∀ n s c r, walk F L H next n s c = some r → F.Sem s := by
  intro n
  induction n with
  | zero => intro s c r h; simp [walk] at h
  | succ n ih =>
    intro s c r h
    simp only [walk] at h
    split at h
    · exact absurd h (by simp)
    · rename_i tag p c' _
      split at h
      · split at h
        · exact absurd h (by simp)
        · rename_i a b hs
          split at h
          · exact absurd h (by simp)
          · rename_i c'' hl
            exact F.split_sound s p a b hs (ih a c' c'' hl) (ih b c'' r h)
      · split at h
        · exact holeOK_sound F H s p (by assumption) hH
        · exact absurd h (by simp)
      · split at h
        · exact leafOK_sound F L s _ p (by assumption)
        · exact absurd h (by simp)

/-- the chunk checker: the whole stream must be read -/
def chk (F : Frame) (L : List (Leaf F)) (H : List F.St) (next : Nat → Option (Nat × Nat × Nat))
    (fuel : Nat) (s : F.St) (c : Nat) : Bool :=
  match walk F L H next fuel s c with
  | some r => r == 0
  | none => false

theorem chk_sound (F : Frame) (L : List (Leaf F)) (H : List F.St) (next : Nat → Option (Nat × Nat × Nat))
    (fuel : Nat) (s : F.St) (c : Nat) (h : chk F L H next fuel s c = true) (hH : ∀ x ∈ H, F.Sem x) :
    F.Sem s := by
  unfold chk at h
  split at h
  · exact walk_sound F L H next hH fuel s c _ (by assumption)
  · exact absurd h (by simp)

end Delta5.Plan.All
