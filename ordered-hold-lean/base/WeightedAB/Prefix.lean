/- The prefix lemma from the read-only readiness review, promoted to the new
   package without any phase-II or closed-loop dependency. -/
import WeightedAB.Model
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

open Set MeasureTheory
noncomputable section
namespace JFIWeighted

/-- Exponential weighting preserves an inequality on *all* unweighted prefixes.
    Individual cell templates may jump; interval integrability suffices. -/
theorem prefix_to_exp {f g : ℝ → ℝ} {L α : ℝ} (hL : 0 ≤ L) (hα : 0 ≤ α)
    (hf : IntervalIntegrable f volume 0 L) (hg : IntervalIntegrable g volume 0 L)
    (hpre : ∀ u ∈ Icc 0 L, (∫ x in 0..u, f x) ≤ ∫ x in 0..u, g x) :
    (∫ x in 0..L, Real.exp (α*(L-x))*f x) ≤ ∫ x in 0..L, Real.exp (α*(L-x))*g x := by
  let k := fun x : ℝ => Real.exp (α*(L-x))
  let p := fun x : ℝ => ∫ t in 0..x, g t - f t
  have kd (x : ℝ) : HasDerivAt k (-(α*k x)) x := by
    have h := (((hasDerivAt_id x).const_sub L).const_mul α).exp
    simpa [k, mul_comm α, mul_assoc] using h
  have hck : ContDiff ℝ 1 k := by dsimp [k]; fun_prop
  have hk := hck.contDiffOn.absolutelyContinuousOnInterval (a := 0) (b := L)
  have hm := hg.sub hf
  have hp : AbsolutelyContinuousOnInterval p 0 L := hm.absolutelyContinuousOnInterval_intervalIntegral (c := 0) (by simp)
  have ppos (u : ℝ) (hu : u ∈ Icc 0 L) : 0 ≤ p u := by
    have sub : uIcc 0 u ⊆ uIcc 0 L := by rw [uIcc_of_le hu.1, uIcc_of_le hL]; exact Icc_subset_Icc_right hu.2
    rw [show p u = (∫ x in 0..u, g x) - (∫ x in 0..u, f x) from intervalIntegral.integral_sub (hg.mono_set sub) (hf.mono_set sub)]
    exact sub_nonneg.mpr (hpre u hu)
  have ibp := hk.integral_mul_deriv_eq_deriv_mul hp
  have eq : (∫ x in 0..L, k x * deriv p x) = ∫ x in 0..L, k x * (g x-f x) := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hm.ae_hasDerivAt_integral] with x hx hu
    rw [show deriv p x = g x-f x from (hx (uIoc_subset_uIcc hu) 0 (by simp)).deriv]
  have sgn : (∫ x in 0..L, deriv k x * p x) ≤ 0 := by
    rw [intervalIntegral.integral_of_le hL]
    apply integral_nonpos_of_ae
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := 0) (b := L))] with x hx
    change deriv k x * p x ≤ 0
    rw [(kd x).deriv]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mul_nonneg hα (Real.exp_pos _).le)) (ppos x (Ioc_subset_Icc_self hx))
  have z : p 0 = 0 := by simp [p]
  rw [eq, z, mul_zero, sub_zero] at ibp
  have sub : (∫ x in 0..L, k x * (g x-f x)) = (∫ x in 0..L, k x*g x) - ∫ x in 0..L, k x*f x := by
    simp_rw [mul_sub]
    exact intervalIntegral.integral_sub (hg.continuousOn_mul hck.continuous.continuousOn) (hf.continuousOn_mul hck.continuous.continuousOn)
  rw [sub] at ibp
  have nn := mul_nonneg (Real.exp_pos (α*(L-L))).le (ppos L ⟨hL,le_rfl⟩)
  change 0 ≤ k L * p L at nn
  change (∫ x in 0..L, k x*f x) ≤ ∫ x in 0..L, k x*g x
  linarith only [ibp, sgn, nn]

end JFIWeighted
