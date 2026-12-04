import WeightedAB.Main
import WeightedAB.Examples

open Set MeasureTheory Filter JFIWeighted
noncomputable section
namespace WeightedABClient

-- Restate the physical sign, moving upper endpoint and *fixed active source*
-- without using the raw integral helper, and require equality of maps at zero weight.
theorem protocol_client {h d α : ℝ} (hh : 0<h) (hd : 0≤d) (ha : 0≤α) (S : JFI.Schedule h d) :
    (∀ f : JFI.HalfL2, ∀ᵐ t ∂volume.restrict (Ici (0:ℝ)),
      (t < S.a 0 → (weightedHalfLink hh hd ha S f) t = 0) ∧
      ∀ k : ℕ, S.a k ≤ t → t < S.a (k+1) →
        (weightedHalfLink hh hd ha S f) t = -(∫ v in S.s k..t, Real.exp (α*(t-v)) * f v)) ∧
    weightedHalfLink hh hd (show 0 ≤ (0:ℝ) from le_rfl) S = JFI.halfLink hh hd S := by
  obtain ⟨act, zero⟩ := phaseA hh hd ha S
  refine ⟨fun f => ?_,zero⟩
  filter_upwards [act f] with t ht
  exact ⟨ht.1,fun k hl hr => ht.2 k ⟨hl,hr⟩⟩

-- The image ranges over ALL members at these budgets, not just the witness.
theorem fractional_family :
    let w := fun S : JFI.Schedule 1 (3/2) => ‖weightedHalfLink (by norm_num) (by norm_num) (α := 1) (by norm_num) S‖
    IsGreatest (w '' {S | (∀ k, (1/4:ℝ) ≤ S.s (k+1)-S.s k) ∧
      (∀ k, (1/5:ℝ) ≤ S.a k-S.s k) ∧ 1+3/2 ≤ S.a 0 ∧ S.a 0 ≤ 3})
      (w (JFI.uniform 1 (3/2) (by norm_num) (by norm_num))) :=
  (phaseB (h := 1) (d := 3/2) (l := 1/4) (δ := 1/5) (H := 3) (α := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2.2

theorem compare_tied_link :
    JFI.Original (1/4) (1/5) 3 ties ∧
    ‖weightedHalfLink (by norm_num) (by norm_num) zero_le_one ties‖ ≤
      ‖weightedHalfLink (by norm_num) (by norm_num) zero_le_one (JFI.uniform 1 (3/2) (by norm_num) (by norm_num))‖ :=
  ⟨ties_legal, fractional_family.2 ⟨ties,ties_legal,rfl⟩⟩

theorem unit_budget : JFI.Original 1 0 1 unitSchedule :=
  JFI.uniform_original (by norm_num) le_rfl le_rfl le_rfl (by norm_num)

theorem unit_pulse :
    (⇑(weightedHalfLink (by norm_num) le_rfl zero_le_one unitSchedule (intervalInput 1 2))
      =ᵐ[volume.restrict (Ioo 1 2)] fun t => 1-Real.exp (t-1)) ∧
    (⇑(JFI.halfLink (by norm_num) le_rfl unitSchedule (intervalInput 1 2))
      =ᵐ[volume.restrict (Ioo 1 2)] fun t => 1-t) := ⟨unit_weighted_action,unit_unweighted_action⟩

#check JFIWeighted.phaseA
#check JFIWeighted.phaseB
#check fractional_family
#check unit_pulse
#print axioms JFIWeighted.phaseA
#print axioms JFIWeighted.phaseB
#print axioms JFIWeighted.half_protocol
#print axioms JFIWeighted.half_zero
#print axioms JFIWeighted.half_norm_le_iff
#print axioms JFIWeighted.coarse_gain
#print axioms JFIWeighted.uniform_cell_bound
#print axioms JFIWeighted.smoothing
#print axioms JFIWeighted.finite_super
#print axioms JFIWeighted.prefix_to_exp
#print axioms JFIWeighted.packed_row
#print axioms JFIWeighted.packed_col
#print axioms JFIWeighted.schedule_gain_of_super
#print axioms JFIWeighted.le_uniform
#print axioms JFIWeighted.ties_legal
#print axioms JFIWeighted.ties_first_six
#print axioms JFIWeighted.ties_weighted_before
#print axioms JFIWeighted.ties_weighted_action
#print axioms JFIWeighted.unit_weighted_ne_unweighted
#print axioms WeightedABClient.protocol_client
#print axioms WeightedABClient.fractional_family
#print axioms WeightedABClient.compare_tied_link
#print axioms WeightedABClient.unit_budget
#print axioms WeightedABClient.unit_pulse
end WeightedABClient
