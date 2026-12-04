import Phase2.Model
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.Order.ProjIcc

open Set MeasureTheory Filter
noncomputable section
namespace JFI180.LocalFixed

private abbrev Space (T : ℝ) := C(Icc (0 : ℝ) T, State)

variable {T : ℝ} (hT : 0 ≤ T)

/-- Recover a physical path from its exponentially weighted representative. The
projection merely extends the path outside the interval used in the equation. -/
private def unpack (z : Space T) : Path := fun t =>
  Real.exp (24 * t) • z (projIcc 0 T hT t)

private theorem unpack_cont (z : Space T) : Continuous (unpack hT z) :=
  (Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul
    (z.continuous.comp continuous_projIcc)

private def pack (y : Path) (hy : ContinuousOn y (Icc 0 T)) : Space T where
  toFun t := Real.exp (-(24 * (t : ℝ))) • y t
  continuous_toFun := (Real.continuous_exp.comp ((continuous_const.mul continuous_subtype_val).neg)).smul
    (continuousOn_iff_continuous_domRestrict.mp hy)

private theorem unpack_pack (y : Path) (hy : ContinuousOn y (Icc 0 T)) :
    EqOn (unpack hT (pack y hy)) y (Icc 0 T) := by
  intro t ht
  simp [unpack, pack, projIcc_of_mem hT ht, smul_smul, ← Real.exp_add]

variable (F : Path → Path) (x0 : State)
variable (hi : ∀ (x : Path) {b : ℝ}, 0 ≤ b → ContinuousOn x (Icc 0 b) →
  IntervalIntegrable (F x) volume 0 b)

private def step (z : Space T) : Space T where
  toFun t := Real.exp (-(24 * (t : ℝ))) • (x0 + ∫ s in 0..(t : ℝ), F (unpack hT z) s)
  continuous_toFun := by
    have hc := intervalIntegral.continuousOn_primitive_interval'
      (hi _ hT (unpack_cont hT z).continuousOn) left_mem_uIcc
    rw [uIcc_of_le hT] at hc
    exact (Real.continuous_exp.comp ((continuous_const.mul continuous_subtype_val).neg)).smul
      (continuous_const.add (continuousOn_iff_continuous_domRestrict.mp hc))

variable (hd : ∀ x y : Path, ∀ {t B : ℝ}, 0 ≤ t → 0 ≤ B →
  (∀ s ∈ Icc 0 t, ‖x s - y s‖ ≤ Real.exp (24*s)*B) →
    ‖F x t - F y t‖ ≤ 12*Real.exp (24*t)*B)
variable (hk : ∀ {t B : ℝ}, 0 ≤ t → 0 ≤ B →
  (∫ s in 0..t, 12 * Real.exp (24*s)*B) ≤ (1/2)*Real.exp (24*t)*B)

include hT hi hd hk

private theorem step_contracting : ContractingWith (1/2) (step hT F x0 hi) := by
  refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun z w => ?_⟩
  change dist _ _ ≤ ((1:ℝ)/2) * dist z w
  apply (ContinuousMap.dist_le (by positivity)).mpr
  intro t
  have ht : 0 ≤ (t : ℝ) := t.2.1
  have hh (s : ℝ) : ‖unpack hT z s - unpack hT w s‖ ≤ Real.exp (24*s)*dist z w := by
    rw [unpack, unpack, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left (by simpa only [← dist_eq_norm] using
      (ContinuousMap.dist_apply_le_dist (f := z) (g := w) (projIcc 0 T hT s))) (Real.exp_pos _).le
  have hbound : ‖∫ s in 0..(t:ℝ), F (unpack hT z) s - F (unpack hT w) s‖ ≤
      (1/2)*Real.exp (24*(t:ℝ))*dist z w := by
    refine le_trans (intervalIntegral.norm_integral_le_of_norm_le ht ?_ ?_) (hk ht dist_nonneg)
    · exact ae_of_all _ fun v hv => hd _ _ hv.1.le dist_nonneg fun s _ => hh s
    · exact (by fun_prop : Continuous (fun s : ℝ => 12 * Real.exp (24*s)*dist z w)).intervalIntegrable ..
  change dist (Real.exp _ • (x0 + _)) (Real.exp _ • (x0 + _)) ≤ _
  rw [dist_eq_norm, ← smul_sub, add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub
    (hi _ ht (unpack_cont hT z).continuousOn) (hi _ ht (unpack_cont hT w).continuousOn),
    norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  refine (mul_le_mul_of_nonneg_left hbound (Real.exp_pos _).le).trans_eq ?_
  rw [Real.exp_neg]; field_simp

/-- Bielecki fixed-point argument for a causal integral equation. The majorants
are pointwise bounds on the field and its scalar integration kernel. -/
theorem volterra_wellposed
    (he : ∀ {x y : Path}, EqOn x y (Icc 0 T) → EqOn (F x) (F y) (Icc 0 T)) :
    let Sol := fun x : Path => ContinuousOn x (Icc 0 T) ∧
      ∀ t ∈ Icc 0 T, x t = x0 + ∫ s in 0..t, F x s
    ∃ x, Sol x ∧ ∀ y, Sol y → EqOn y x (Icc 0 T) := by
  dsimp only
  let A := step hT F x0 hi
  have hA : ContractingWith (1/2) A := step_contracting hT F x0 hi hd hk
  let z := hA.fixedPoint A
  have hz : A z = z := hA.fixedPoint_isFixedPt
  refine ⟨unpack hT z, ⟨(unpack_cont hT z).continuousOn, ?_⟩, ?_⟩
  · intro t ht
    have h := congrArg (fun f : Space T => f ⟨t, ht⟩) hz
    change Real.exp (-(24*t)) • (x0 + ∫ s in 0..t, F (unpack hT z) s) = z ⟨t, ht⟩ at h
    simp [unpack, projIcc_of_mem hT ht, ← h, smul_smul, ← Real.exp_add]
  · intro y hy
    let w := pack y hy.1
    have hw : EqOn (unpack hT w) y (Icc 0 T) := unpack_pack hT y hy.1
    have hwfix : A w = w := by
      ext1 t
      change Real.exp _ • (x0 + ∫ s in 0..(t:ℝ), F (unpack hT w) s) = Real.exp _ • y t
      rw [hy.2 t t.2]
      congr 2
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le t.2.1]
      exact (he hw).mono (Icc_subset_Icc_right t.2.2)
    have hwz : w = z := hA.fixedPoint_unique hwfix
    simpa only [hwz] using hw.symm

end JFI180.LocalFixed
