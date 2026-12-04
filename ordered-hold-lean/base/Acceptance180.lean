import Phase2.Main
import Phase2.Regression

open Set JFI180
noncomputable section

/-- Independent reading of the negative goal: the literal matrix LMI and rational budgets,
    not the definition used by the two-vector arithmetic proof. -/
example : ¬ ∃ (P : Eq101.M2) (ρ : Fin 2 → ℝ), P.PosDef ∧ (∀ i, 0 < ρ i) ∧
    (-(Eq101.lmi P ρ (3/40+2*(3/5)/Real.pi) (3/40+2*(9/50)/Real.pi))).PosDef :=
  separation180.2.2

/-- Test the outermost, uniform-in-the-timing quantifier using square-root Euclidean norms. -/
example : ∃ M : ℝ, 0 < M ∧ ∀ (S : Timing), S.Legal → ∀ x0 u : State, ∀ x : Path,
    PhysicalSolution S x0 u x → ∀ t ≥ 0,
      Real.sqrt ((x t).1^2+(x t).2^2) ≤ M*Real.exp (-(1/10000:ℝ)*t)*
        max (Real.sqrt (x0.1^2+x0.2^2)) (Real.sqrt (u.1^2+u.2^2)) := by
  obtain ⟨M,hM,h⟩ := separation180.1
  exact ⟨M,hM,fun S hS x0 u => (h S hS x0 u).2⟩

#check JFI180.separation180
#print JFI180.PhysicalSolution
#print JFI180.MatrixCert
#print axioms JFI180.separation180
#print axioms JFI180.physical_iff
#print axioms JFI180.wellposed
#print axioms JFI180.represents_raw
#print axioms JFI180.asynchronous_legal
#print axioms JFI180.asynchronous_ties
#print axioms JFI180.held_before
#print axioms JFI180.held_active
#print axioms JFI180.gain_one
#print axioms JFI180.gain_two
#print axioms JFI180.inflate_one
#print axioms JFI180.inflate_two
#print axioms JFI180.hard_weighted
#print axioms JFI180.cert_diss
#print axioms JFI180.error_one
#print axioms JFI180.error_two
#print axioms JFI180.storage_evolution
#print axioms JFI180.energy_before_startcost
#print axioms JFI180.startup_cost
#print axioms JFI180.uniform_decay
#print axioms JFI180.Eq101.plant_mulVec
#print axioms JFI180.matrixCert_iff
#print axioms JFI180.sharp_matrix
#print axioms JFI180.no_split_matrix
#print axioms JFI180.initial_hold_matters
