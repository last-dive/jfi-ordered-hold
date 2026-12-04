import Phase2.LocalFixed
import Phase2.Lipschitz
import Phase2.Regular

open Set
namespace JFI180

/-- There is a unique physical history on each finite nonnegative horizon.
Values of a path outside that horizon are not part of uniqueness. -/
theorem wellposed_on (S : Timing) (x0 u : State) (T : ℝ) (hT : 0 ≤ T) :
    ∃ x, SolutionOn S x0 u T x ∧ ∀ y, SolutionOn S x0 u T y → EqOn y x (Icc 0 T) :=
  LocalFixed.volterra_wellposed hT (rhs S u) x0 (rhs_integrable_on S u)
    (rhs_diff_bound S u) (fun ht hB => kernel_bound ht hB) (fun h => rhs_eqOn S u h)

end JFI180
