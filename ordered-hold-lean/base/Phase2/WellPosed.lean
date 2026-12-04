import Phase2.LocalToGlobal
import Phase2.LocalExist

open Set
namespace JFI180

/-- For every timing and every pair of initial states there is exactly one physical
trajectory on the nonnegative half-line. Values before time zero are immaterial. -/
theorem wellposed (S : Timing) (x0 u : State) :
    ∃ x, Solution S x0 u x ∧ ∀ y, Solution S x0 u y → EqOn y x (Ici 0) :=
  global_of_local S x0 u (wellposed_on S x0 u)

end JFI180
