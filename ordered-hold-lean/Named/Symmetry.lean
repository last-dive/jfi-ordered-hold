import Named.CellModel
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.InnerProductSpace.Adjoint

open Set MeasureTheory
open scoped InnerProductSpace

namespace JFID

variable {h d α : ℝ} {K : CellSpace h →L[ℝ] CellSpace h}

private theorem kernel_flip (u w : ℝ) : kernel h d α u w = kernel h d α w u := by
  simp only [kernel, add_comm u w]

/-- The kernel paired against two cell tests is integrable on the product cell. -/
theorem integrable_kernel_tests
    (hm : Measurable (fun z : ℝ × ℝ => kernel h d α z.1 z.2))
    (bound : ∃ M : ℝ, 0 ≤ M ∧ ∀ u ∈ Icc 0 h, ∀ w ∈ Icc 0 h, |kernel h d α u w| ≤ M)
    (g f : CellSpace h) : Integrable
      (fun z : ℝ × ℝ => kernel h d α z.1 z.2 * (g z.1 * f z.2)) ((μ h).prod (μ h)) := by
  obtain ⟨M, _, hM⟩ := bound
  have L1 (v : CellSpace h) : Integrable (fun u => v u) (μ h) :=
    (Lp.memLp v).integrable (by norm_num)
  refine ((L1 g).mul_prod (L1 f)).bdd_mul (c := M) hm.aestronglyMeasurable ?_
  have hc : ∀ᵐ u ∂μ h, u ∈ Icc 0 h :=
    (ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := 0) (b := h))).mono
      (fun _ hu => ⟨hu.1.le, hu.2.le⟩)
  filter_upwards [Measure.quasiMeasurePreserving_fst.tendsto_ae hc,
    Measure.quasiMeasurePreserving_snd.tendsto_ae hc] with z hu hw
  exact hM z.1 hu z.2 hw

private theorem inner_act_iterated (act : Acts d α K) (f g : CellSpace h) :
    ⟪K f, g⟫_ℝ = ∫ u, ∫ w, kernel h d α u w * (g u * f w) ∂μ h ∂μ h := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [act f] with u hu
  simp only [Real.inner_apply, hu]
  rw [← integral_mul_const]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun w => by ring

/-- Fubini swaps the two tests because the explicit kernel depends on `u + w`. -/
theorem symm_inner (act : Acts d α K)
    (hm : Measurable (fun z : ℝ × ℝ => kernel h d α z.1 z.2))
    (bound : ∃ M : ℝ, 0 ≤ M ∧ ∀ u ∈ Icc 0 h, ∀ w ∈ Icc 0 h, |kernel h d α u w| ≤ M)
    (f g : CellSpace h) : ⟪K f, g⟫_ℝ = ⟪f, K g⟫_ℝ := by
  rw [inner_act_iterated act f g, real_inner_comm (K g) f, inner_act_iterated act g f]
  rw [integral_integral_swap (f := fun u w => kernel h d α u w * (g u * f w))
    (integrable_kernel_tests hm bound g f)]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun w => integral_congr_ae ?_
  exact Filter.Eventually.of_forall fun u => by
    dsimp only
    rw [kernel_flip u w, mul_comm (g u) (f w)]

-- Keep the named positivity hypothesis in the open-cell interface; Fubini alone does not need it.
set_option linter.unusedVariables false in
/-- Every bounded cell operator realizing the kernel action is self-adjoint. -/
theorem symmetric_of_acts {h d α : ℝ} (hh : 0 < h) {K : CellSpace h →L[ℝ] CellSpace h}
    (act : Acts d α K)
    (hm : Measurable (fun z : ℝ × ℝ => kernel h d α z.1 z.2))
    (bound : ∃ M : ℝ, 0 ≤ M ∧ ∀ u ∈ Icc 0 h, ∀ w ∈ Icc 0 h, |kernel h d α u w| ≤ M) :
    IsSelfAdjoint K :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr (symm_inner act hm bound)

end JFID
