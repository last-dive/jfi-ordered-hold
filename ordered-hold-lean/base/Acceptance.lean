import JFI
import JFI.TimingTest

open Set MeasureTheory JFI
noncomputable section

/-- Readable cross-check with the physical timing predicate and scalar residual unfolded. -/
example {h d l δ H z : ℝ} (hl : 0 < l) (hlh : l ≤ h) (hδ : 0 ≤ δ) (hδd : δ ≤ d)
    (start : h+d ≤ H) (zmem : 0 < z ∧ z ≤ Real.pi/4)
    (zeq : 2*((⌊d/h⌋₊ : ℝ)+1)*Real.sin z - Real.cos z -
        Real.sin ((1-2*(d/h-(⌊d/h⌋₊:ℝ)))*z) = 0) :
    IsGreatest ((fun S => ‖halfLink (hl.trans_le hlh) (hδ.trans hδd) S‖) ''
      {S : Schedule h d | (∀ k, l ≤ S.s (k+1)-S.s k) ∧
        (∀ k, δ ≤ S.a k-S.s k) ∧ h+d ≤ S.a 0 ∧ S.a 0 ≤ H}) (h/(2*z)) :=
  ((phaseOne hl hlh hδ hδd start).2 z ⟨zmem,zeq⟩).1

example (h : ℝ) (hh : 0 < h) : ‖halfLink hh le_rfl (uniform h 0 hh le_rfl)‖ = 2*h/Real.pi :=
  (norm_halfLink hh _ _).trans (uniform_norm_zero_delay hh)

#check JFI.phaseOne
#check JFI.halfLink_on_protocol
#check JFI.of_original_times
#check JFI.vector_phase_one
#print axioms JFI.phaseOne
#print axioms JFI.halfLink_on_protocol
#print axioms JFI.of_original_times
#print axioms JFI.Schedule.holding_exists
#print axioms JFI.root_unique
#print axioms JFI.cellData_of_residual
#print axioms JFI.tail_incr
#print axioms JFI.packing_row
#print axioms JFI.packing_col
#print axioms JFI.weighted_schur
#print axioms JFI.schedule_upper
#print axioms JFI.uniform_lower
#print axioms JFI.two_sided
#print axioms JFI.norm_halfLink
#print axioms JFI.uniform_norm_eq
#print axioms JFI.uniform_norm_zero_delay
#print axioms JFI.uniform_norm_nat_mul
#print axioms JFI.uniform_norm_half_cell
#print axioms JFI.TimingTest.ties_latest
#print axioms JFI.vector_phase_one
#print axioms JFI.isVectorGain_iff
