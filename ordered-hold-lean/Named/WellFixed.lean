import Named.ClosedModel
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.Order.ProjIcc

open Set MeasureTheory Filter
noncomputable section
namespace JFID.CL.WellFixed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
private abbrev Path (E : Type*) := ℝ → E
private abbrev Space (E : Type*) [TopologicalSpace E] (T : ℝ) := C(Icc (0 : ℝ) T, E)

variable {T : ℝ} (hT : 0 ≤ T) (k : ℝ)

private def unpack (z : Space E T) : Path E := fun t =>
  Real.exp (2*k*t) • z (projIcc 0 T hT t)

private theorem unpack_cont (z : Space E T) : Continuous (unpack hT k z) :=
  (Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul
    (z.continuous.comp continuous_projIcc)

private def pack (y : Path E) (hy : ContinuousOn y (Icc 0 T)) : Space E T where
  toFun t := Real.exp (-(2*k*(t : ℝ))) • y t
  continuous_toFun := (Real.continuous_exp.comp ((continuous_const.mul continuous_subtype_val).neg)).smul
    (continuousOn_iff_continuous_domRestrict.mp hy)

private theorem unpack_pack (y : Path E) (hy : ContinuousOn y (Icc 0 T)) :
    EqOn (unpack hT k (pack k y hy)) y (Icc 0 T) := by
  intro t ht
  simp [unpack, pack, projIcc_of_mem hT ht, smul_smul, ← Real.exp_add]

variable (F : Path E → Path E) (x0 : E)
variable (hi : ∀ (x : Path E) {b : ℝ}, 0 ≤ b → ContinuousOn x (Icc 0 b) →
  IntervalIntegrable (F x) volume 0 b)

private def step (z : Space E T) : Space E T where
  toFun t := Real.exp (-(2*k*(t : ℝ))) • (x0 + ∫ s in 0..(t : ℝ), F (unpack hT k z) s)
  continuous_toFun := by
    have hc := intervalIntegral.continuousOn_primitive_interval'
      (hi _ hT (unpack_cont hT k z).continuousOn) left_mem_uIcc
    rw [uIcc_of_le hT] at hc
    exact (Real.continuous_exp.comp ((continuous_const.mul continuous_subtype_val).neg)).smul
      (continuous_const.add (continuousOn_iff_continuous_domRestrict.mp hc))

private theorem kernel_bound {t B : ℝ} (ht : 0 ≤ t) (hB : 0 ≤ B) :
    (∫ s in 0..t, k * Real.exp (2*k*s)*B) ≤ (1/2)*Real.exp (2*k*t)*B := by
  let g (s : ℝ) := (1/2)*Real.exp (2*k*s)*B
  have hd (s : ℝ) : HasDerivAt g (k*Real.exp (2*k*s)*B) s := by
    have hh := ((((hasDerivAt_id s).const_mul (2*k)).exp).const_mul (1/2)).mul_const B
    rw [show k*Real.exp (2*k*s)*B = (1/2)*(Real.exp (2*k*s)*(2*k*1))*B by ring]
    exact hh
  have hcont : Continuous (fun s : ℝ => k*Real.exp (2*k*s)*B) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht (fun s _ => (hd s).continuousAt.continuousWithinAt)
    (fun s _ => hd s) (hcont.intervalIntegrable ..)]
  exact sub_le_self _ (by dsimp [g]; positivity)

variable (hd : ∀ x y : Path E, ∀ {t B : ℝ}, 0 ≤ t → 0 ≤ B →
  (∀ s ∈ Icc 0 t, ‖x s - y s‖ ≤ Real.exp (2*k*s)*B) →
    ‖F x t - F y t‖ ≤ k*Real.exp (2*k*t)*B)

include hT hi hd

private theorem step_contracting : ContractingWith (1/2) (step hT k F x0 hi) := by
  refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun z w => ?_⟩
  change dist _ _ ≤ ((1:ℝ)/2) * dist z w
  apply (ContinuousMap.dist_le (by positivity)).mpr
  intro t
  have ht : 0 ≤ (t : ℝ) := t.2.1
  have hh (s : ℝ) : ‖unpack hT k z s - unpack hT k w s‖ ≤ Real.exp (2*k*s)*dist z w := by
    rw [unpack, unpack, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left (by simpa only [← dist_eq_norm] using
      (ContinuousMap.dist_apply_le_dist (f := z) (g := w) (projIcc 0 T hT s))) (Real.exp_pos _).le
  have hbound : ‖∫ s in 0..(t:ℝ), F (unpack hT k z) s - F (unpack hT k w) s‖ ≤
      (1/2)*Real.exp (2*k*(t:ℝ))*dist z w := by
    refine le_trans (intervalIntegral.norm_integral_le_of_norm_le ht ?_ ?_) (kernel_bound k ht dist_nonneg)
    · exact ae_of_all _ fun v hv => hd _ _ hv.1.le dist_nonneg fun s _ => hh s
    · exact (by fun_prop : Continuous (fun s : ℝ => k * Real.exp (2*k*s)*dist z w)).intervalIntegrable ..
  change dist (Real.exp _ • (x0 + _)) (Real.exp _ • (x0 + _)) ≤ _
  rw [dist_eq_norm, ← smul_sub, add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub
    (hi _ ht (unpack_cont hT k z).continuousOn) (hi _ ht (unpack_cont hT k w).continuousOn),
    norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  refine (mul_le_mul_of_nonneg_left hbound (Real.exp_pos _).le).trans_eq ?_
  rw [Real.exp_neg]; field_simp

variable [CompleteSpace E]

/-- On every nonnegative horizon, exponential weighting makes the Volterra update
contract by a factor of two. No smallness of the Lipschitz constant is required. -/
theorem volterra_wellposed
    (he : ∀ {x y : ℝ → E}, EqOn x y (Icc 0 T) → EqOn (F x) (F y) (Icc 0 T)) :
    let SolOn := fun x : ℝ → E => ContinuousOn x (Icc 0 T) ∧
      ∀ t ∈ Icc 0 T, x t = x0 + ∫ s in 0..t, F x s
    ∃ x, SolOn x ∧ ∀ y, SolOn y → EqOn y x (Icc 0 T) := by
  dsimp only
  let A := step hT k F x0 hi
  have hA : ContractingWith (1/2) A := step_contracting hT k F x0 hi hd
  let z := hA.fixedPoint A
  have hz : A z = z := hA.fixedPoint_isFixedPt
  refine ⟨unpack hT k z, ⟨(unpack_cont hT k z).continuousOn, ?_⟩, ?_⟩
  · intro t ht
    have h := congrArg (fun f : Space E T => f ⟨t, ht⟩) hz
    change Real.exp (-(2*k*t)) • (x0 + ∫ s in 0..t, F (unpack hT k z) s) = z ⟨t, ht⟩ at h
    simp [unpack, projIcc_of_mem hT ht, ← h, smul_smul, ← Real.exp_add]
  · intro y hy
    let w := pack k y hy.1
    have hw : EqOn (unpack hT k w) y (Icc 0 T) := unpack_pack hT k y hy.1
    have hwfix : A w = w := by
      ext1 t
      change Real.exp _ • (x0 + ∫ s in 0..(t:ℝ), F (unpack hT k w) s) = Real.exp _ • y t
      rw [hy.2 t t.2]
      congr 2
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le t.2.1]
      exact (he hw).mono (Icc_subset_Icc_right t.2.2)
    have hwz : w = z := hA.fixedPoint_unique hwfix
    simpa only [hwz] using hw.symm

end JFID.CL.WellFixed
