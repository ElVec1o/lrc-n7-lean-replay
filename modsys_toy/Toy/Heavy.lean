module
public section

def sumTo : Nat → Nat → Nat
  | 0, acc => acc
  | n+1, acc => sumTo n (acc + n)

private def bigsum (n : Nat) : Nat := sumTo n 0

/-- heavy: kernel evaluation -/
theorem heavy_ok : sumTo 100000 0 = 4999950000 := by decide +kernel

private theorem priv_heavy : bigsum 50000 = 1249975000 := by decide +kernel

theorem heavy_via_private : sumTo 50000 0 = 1249975000 := priv_heavy

theorem uses_choice : ∀ p : Prop, p ∨ ¬ p := fun p => Classical.em p

theorem uses_native : sumTo 1000 0 = 499500 := by native_decide

def pubdef : Nat := 7
@[expose] def exposeddef : Nat := 8

private theorem pc : ∀ p : Prop, p ∨ ¬ p := fun p => Classical.em p
theorem pub_c : ∀ p : Prop, p ∨ ¬ p := pc
