import Named.RowModel
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.Order.ProjIcc

open Set MeasureTheory Metric BoundedContinuousFunction
open scoped BoundedContinuousFunction InnerProductSpace
noncomputable section
namespace JFID

section Evaluation
variable {X E : Type*} [PseudoMetricSpace X] [CompactSpace X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Evaluation of a Hilbert vector against a continuous family of rows. -/
private def rowEval (R : X →ᵇ E) : E →L[ℝ] (X →ᵇ ℝ) :=
  let L : E →ₗ[ℝ] (X →ᵇ ℝ) :=
    { toFun := fun f => mkOfCompact ⟨fun x => ⟪R x, f⟫_ℝ, R.continuous.inner continuous_const⟩
      map_add' := fun f g => by ext x; exact inner_add_right _ _ _
      map_smul' := fun c f => by ext x; exact real_inner_smul_right _ _ _ }
  L.mkContinuous ‖R‖ fun f => by
    apply (BoundedContinuousFunction.norm_le (mul_nonneg (norm_nonneg _) (norm_nonneg _))).2
    intro x
    exact (norm_inner_le_norm (𝕜 := ℝ) (R x) f).trans
      (mul_le_mul_of_nonneg_right (R.norm_coe_le_norm x) (norm_nonneg _))

private theorem rowEval_compact (R : X →ᵇ E) : IsCompactOperator (rowEval R) := by
  let A := (rowEval R) '' closedBall (0 : E) 1
  apply (isCompactOperator_iff_isCompact_closure_image_closedBall (rowEval R).toLinearMap
    (r := 1) zero_lt_one).2
  apply arzela_ascoli (closedBall (0 : ℝ) ‖R‖) (isCompact_closedBall ..) A
  · rintro _ x ⟨f, hf, rfl⟩
    have hf' : ‖f‖ ≤ 1 := by simpa using hf
    rw [mem_closedBall, dist_zero_right]
    exact (norm_inner_le_norm (𝕜 := ℝ) (R x) f).trans <|
      (mul_le_of_le_one_right (norm_nonneg _) hf').trans (R.norm_coe_le_norm _)
  · intro x
    apply Metric.equicontinuousAt_iff.mpr
    intro ε hε
    obtain ⟨δ, hδ, h⟩ := Metric.continuousAt_iff.mp (R.continuous.continuousAt (x := x)) ε hε
    refine ⟨δ, hδ, ?_⟩
    rintro y hy ⟨_, f, hf, rfl⟩
    have hf' : ‖f‖ ≤ 1 := by simpa using hf
    change dist ⟪R x, f⟫_ℝ ⟪R y, f⟫_ℝ < ε
    rw [dist_eq_norm, ← inner_sub_left]
    apply lt_of_le_of_lt (norm_inner_le_norm ..)
    apply lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) hf')
    simpa only [← dist_eq_norm, dist_comm (R x)] using h hy

end Evaluation

/-- A norm-continuous family of cell rows realizes the kernel by a compact operator. -/
theorem compact_of_rows {h d α : ℝ} (hh : 0 < h) (r : Rows h d α) :
    ∃ K : CellSpace h →L[ℝ] CellSpace h, Acts d α K ∧ IsCompactOperator K := by
  let R : Icc (0 : ℝ) h →ᵇ CellSpace h := mkOfCompact ⟨r.row, r.cont⟩
  let p : C(ℝ, Icc (0 : ℝ) h) := ⟨projIcc 0 h hh.le, continuous_projIcc⟩
  let J := (toLp (E := ℝ) 2 (μ h) ℝ).comp (compContinuousCLM ℝ ℝ p)
  refine ⟨J.comp (rowEval R), ?_, (rowEval_compact R).clm_comp J⟩
  intro f
  have hcell : ∀ᵐ u ∂μ h, u ∈ Ioo (0 : ℝ) h := ae_restrict_mem measurableSet_Ioo
  filter_upwards [coeFn_toLp 2 (μ h) ℝ ((rowEval R f).compContinuous p), hcell] with u hu hmem
  apply hu.trans
  change ⟪r.row (projIcc 0 h hh.le u), f⟫_ℝ = _
  let x : Icc (0 : ℝ) h := ⟨u, hmem.1.le, hmem.2.le⟩
  rw [show projIcc 0 h hh.le u = x from projIcc_of_mem hh.le x.property, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [r.spec x] with w hw
  simp only [Real.inner_apply, hw]
  rfl

end JFID
