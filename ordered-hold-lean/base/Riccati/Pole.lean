import Riccati.Model
import Mathlib.MeasureTheory.Function.JacobianOneDim

open Set MeasureTheory
noncomputable section
namespace JFIC

private lemma pole_density_cont {α p : ℝ} (ha : 0 < α) (hp : 0 < p) :
    ContinuousOn (density α p) (Ici 0) := by
  unfold density
  apply ContinuousOn.inv₀ (by fun_prop)
  intro w hw
  have hw' : 0 ≤ w := hw
  exact ne_of_gt (by positivity)

private lemma pole_inv_image : (fun x : ℝ => x⁻¹) '' Ioo 0 1 = Ioi 1 := by
  rw [image_inv_eq_inv, inv_Ioo_0_left (zero_lt_one : (0:ℝ) < 1), inv_one]

private lemma pole_inv_deriv (x : ℝ) (hx : x ∈ Ioo 0 1) :
    HasDerivWithinAt (fun w : ℝ => w⁻¹) (-(x ^ 2)⁻¹) (Ioo 0 1) x :=
  (hasDerivAt_inv hx.1.ne').hasDerivWithinAt

/-- The inversion Jacobian exactly cancels the reciprocal change of denominator. -/
private lemma pole_pullback (α p : ℝ) :
    EqOn (fun x : ℝ => |-(x ^ 2)⁻¹| • density α p x⁻¹) (density α p) (Ioo 0 1) := by
  intro x hx
  have h : x ≠ 0 := hx.1.ne'
  simp only [abs_neg, abs_of_nonneg (inv_nonneg.mpr (sq_nonneg x)), smul_eq_mul, density]
  rw [← mul_inv]
  congr 1
  field_simp [h]
  ring

private theorem pole_chart {α p : ℝ} (ha : 0 < α) (hp : 0 < p) :
    IntegrableOn (density α p) (Ioi 1) ∧ pole α p = travel α p 0 := by
  rw [pole, ← pole_inv_image]
  constructor
  · rw [integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
      pole_inv_deriv inv_injective.injOn, integrableOn_congr_fun (pole_pullback α p) measurableSet_Ioo]
    have hc : ContinuousOn (density α p) (Icc 0 1) :=
      (pole_density_cont ha hp).mono Icc_subset_Ici_self
    exact hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  · rw [integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo pole_inv_deriv inv_injective.injOn,
      setIntegral_congr_fun measurableSet_Ioo (pole_pullback α p), travel,
      intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]

/-- Integrability of the literal pole density on the unbounded interval. -/
theorem density_integrableOn_Ioi {α p : ℝ} (ha : 0 < α) (hp : 0 < p) :
    IntegrableOn (density α p) (Ioi 1) := (pole_chart ha hp).1

/-- The regular reciprocal chart includes the entire time to the first pole. -/
theorem pole_eq_travel {α p : ℝ} (ha : 0 < α) (hp : 0 < p) :
    pole α p = travel α p 0 := (pole_chart ha hp).2

/-- At the transition the denominator is the perfect square `α * (1 + w)^2`. -/
theorem travel_diag {α y : ℝ} (ha : 0 < α) (hy : y ∈ Icc 0 1) :
    travel α α y = (1-y)/(2*α*(1+y)) := by
  have hc : ContinuousOn (density α α) (uIcc y 1) := by
    rw [uIcc_of_le hy.2]
    exact (pole_density_cont ha ha).mono (fun x hx => hy.1.trans hx.1)
  have hd (x : ℝ) (hx : x ∈ uIcc y 1) :
      HasDerivAt (fun w : ℝ => -(α*(1+w))⁻¹) (density α α x) x := by
    rw [uIcc_of_le hy.2] at hx
    have hx0 : 0 ≤ x := hy.1.trans hx.1
    have hden : α*(1+x) ≠ 0 := by positivity
    have hbase : HasDerivAt (fun w : ℝ => α*(1+w)) (α*1) x :=
      ((hasDerivAt_id x).const_add 1).const_mul α
    have heq : density α α x = -(-(α*1)/(α*(1+x))^2) := by
      unfold density
      rw [show 2*α*x + α*(1+x^2) = α*(1+x)^2 by ring]
      field_simp [ha.ne', show (1+x) ≠ 0 by positivity]
    rw [heq]
    exact (hbase.inv hden).neg
  rw [travel, intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]
  have hy0 := hy.1
  field_simp [ha.ne', show (1+y) ≠ 0 by positivity]
  ring

theorem pole_diag {α : ℝ} (ha : 0 < α) : pole α α = 1/(2*α) := by
  rw [pole_eq_travel ha ha, travel_diag ha (show (0:ℝ) ∈ Icc 0 1 by simp)]
  ring

end JFIC
