import LRSpectrumFull.Delta5.K6.Leaves

/-!
# Delta5.K6.Fast.Core: counter-indexed token trees for the K = 6 walker (LEAN_K6TOK, 2026-12-26)

The Opus seat's `nextTok` reads tokens off ONE huge number (`s % 16`, `s / 16 / 2^20` ...), so every step
divides a multi-kilobyte bignum (the quadratic part of the kernel cost).  Here the stream is a balanced
binary tree `TT` of `(tag, payload)` literals and the walker's "rest" is a small counter `c` = number of
tokens still unread; `nextT T n c` reads token number `n - c` in `O(log n)` and returns `c - 1`.
The walker `chk` ends when the rest is `0`, i.e. when all `n` tokens were consumed.
Soundness is `k6_chk_sound` (any decoder): nothing new is trusted.  `AllSem` is the hole bookkeeping.
-/

open Delta5.Plan.All Delta5.K6

namespace Delta5.K6.Fast

/-- balanced token tree: `two m l r` has `m` tokens in `l`. -/
inductive TT where
  | one (tag pl : ℕ)
  | two (m : ℕ) (l r : TT)

def TT.get : TT → ℕ → Option (ℕ × ℕ)
  | .one t p, i => if i = 0 then some (t, p) else none
  | .two m l r, i => if i < m then l.get i else r.get (i - m)

/-- decoder: `c` = number of unread tokens, `n` = total -/
def nextT (T : TT) (n c : ℕ) : Option (ℕ × ℕ × ℕ) :=
  if c = 0 then none else
  match T.get (n - c) with
  | some (t, p) => some (t, p, c - 1)
  | none => none

def AllSem : List KSt → Prop
  | [] => True
  | x :: xs => KSem x ∧ AllSem xs

theorem AllSem.all {l : List KSt} (h : AllSem l) : ∀ x ∈ l, KSem x := by
  induction l with
  | nil => intro x hx; simp at hx
  | cons y ys ih =>
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact h.1
    · exact ih h.2 x hx

end Delta5.K6.Fast
