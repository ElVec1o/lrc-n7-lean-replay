module
public import Toy.Heavy
public section
theorem final : sumTo 100000 0 = 4999950000 ∧ (∀ p : Prop, p ∨ ¬ p) := ⟨heavy_ok, uses_choice⟩
theorem final2 : sumTo 1000 0 = 499500 := uses_native
#print axioms final
#print axioms final2
#print axioms heavy_via_private
