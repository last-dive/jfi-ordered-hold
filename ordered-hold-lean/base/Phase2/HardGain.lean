import Phase2.Model

open Set MeasureTheory Filter
open scoped ENNReal
noncomputable section
namespace JFI180

private theorem weight_pos (t : ℝ) : 0 < wt t := Real.exp_pos _

private theorem weighted_mem {T : ℝ} {f : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Icc 0 T))) :
    MemLp (fun t => wt t * f t) 2 (volume.restrict (Icc 0 T)) := by
  have hw : Continuous wt := by unfold wt; fun_prop
  refine hf.of_le_mul (c := wt T) (hw.aestronglyMeasurable.mul hf.1) ?_
  filter_upwards [ae_restrict_mem (μ := volume) (s := Icc 0 T) measurableSet_Icc] with t ht
  rw [norm_mul, Real.norm_eq_abs (wt t), abs_of_pos (weight_pos t)]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 (by norm_num [rate]))) (norm_nonneg _)

private theorem window_subset {h d T t : ℝ} (S : JFI.Schedule h d) (ht : t ≤ T) :
    S.window t ⊆ Icc 0 T := fun _ hv =>
  ⟨(S.window_nonnegative t hv).1, (S.window_nonnegative t hv).2.trans ht⟩

private theorem weight_in_window {h d t v : ℝ} (S : JFI.Schedule h d) (hv : v ∈ S.window t) :
    wt t ≤ Real.exp (rate*(h+d)) * wt v := by
  obtain ⟨k, _, ht, hkv, _⟩ := hv
  have hh : t ≤ (h+d) + v := by linarith [S.deadline (k+1), S.gap k]
  rw [wt, wt, ← Real.exp_add, ← mul_add]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hh (by norm_num [rate]))

private theorem real_energy {u : ℝ → ℝ} (hu : MemLp u 2 volume) :
    (JFI.energy u).toReal = ∫ t, u t ^ 2 := by
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun t => sq_nonneg (u t)) hu.integrable_sq.1]
  unfold JFI.energy
  congr 1
  apply lintegral_congr
  intro t
  rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _) 2 |>.symm, Real.norm_eq_abs, sq_abs]

private theorem gain_integral {h d g : ℝ} (S : JFI.Schedule h d) (hg : JFI.IsGain S g)
    {u : ℝ → ℝ} (hu : MemLp u 2 volume) :
    (∫ t, S.output u t ^ 2) ≤ g^2 * ∫ t, u t ^ 2 := by
  have hu' : JFI.energy u ≠ ∞ := by
    rw [JFI.energy_eq_eLpNorm_sq]; exact ENNReal.pow_ne_top hu.2.ne
  have hm := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) hu') (hg.2 u hu)
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hg.1,
    real_energy hu, real_energy (S.output_memLp hg hu)] using hm

/-- The finite-horizon estimate uses the unweighted gain only on inputs cut off at T.
The factor in front of that gain accounts for the age of each sample in the window. -/
theorem hard_weighted {h d g : ℝ} (S : JFI.Schedule h d) (hg : JFI.IsGain S g)
    (f : ℝ → ℝ) (hf : Loc2 f) (T : ℝ) (hT : 0 ≤ T) :
    (∫ t in 0..T, (wt t * S.output f t)^2) ≤
      (Real.exp (rate*(h+d))*g)^2 * ∫ t in 0..T, (wt t * f t)^2 := by
  let K := Icc (0 : ℝ) T
  have hK : MeasurableSet K := measurableSet_Icc
  let C := Real.exp (rate*(h+d))
  let u := K.indicator (fun v => ‖wt v * f v‖)
  have hu : MemLp u 2 volume := (memLp_indicator_iff_restrict hK).mpr (weighted_mem (hf T hT)).norm
  have ho := S.output_memLp hg hu
  have hcut : MemLp (K.indicator f) 2 volume := (memLp_indicator_iff_restrict hK).mpr (hf T hT)
  have eqcut (t : ℝ) (ht : t ∈ K) : S.output (K.indicator f) t = S.output f t := by
    exact setIntegral_congr_fun (S.window_meas t) (fun v hv => indicator_of_mem (window_subset S ht.2 hv) _)
  have hout : MemLp (S.output f) 2 (volume.restrict K) :=
    ((S.output_memLp hg hcut).restrict K).ae_eq ((ae_restrict_iff' hK).mpr (ae_of_all _ eqcut))
  have hpoint (t : ℝ) (ht : t ∈ K) : ‖wt t * S.output f t‖ ≤ C * S.output u t := by
    rw [norm_mul, Real.norm_eq_abs (wt t), abs_of_pos (weight_pos t)]
    calc
      wt t * ‖S.output f t‖ ≤ wt t * ∫ v in S.window t, ‖f v‖ :=
        mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm f) (Real.exp_pos _).le
      _ = ∫ v in S.window t, wt t * ‖f v‖ := (integral_const_mul _ _).symm
      _ ≤ ∫ v in S.window t, C * u v := by
        have hi := (S.integrableOn_window hcut t).norm.const_mul (wt t)
        apply setIntegral_mono_on (hi.congr ?_) ((S.integrableOn_window hu t).const_mul C) (S.window_meas t)
        · intro v hv
          have hmem : v ∈ K := window_subset S ht.2 hv
          change wt t * ‖f v‖ ≤ C * K.indicator (fun x => ‖wt x * f x‖) v
          rw [indicator_of_mem hmem, norm_mul, Real.norm_eq_abs (wt v), abs_of_pos (weight_pos v), ← mul_assoc]
          exact mul_le_mul_of_nonneg_right (weight_in_window S hv) (norm_nonneg (f v))
        · filter_upwards [ae_restrict_mem (μ := volume) (S.window_meas t)] with v hv
          change wt t * ‖K.indicator f v‖ = wt t * ‖f v‖
          rw [indicator_of_mem (window_subset S ht.2 hv : v ∈ K)]
      _ = C * S.output u t := integral_const_mul _ _
  have heqin : (∫ v, u v ^ 2) = ∫ v in K, (wt v * f v)^2 := by
    rw [← integral_indicator hK]
    apply integral_congr_ae; apply ae_of_all; intro v
    by_cases hv : v ∈ K <;> simp [u, hv, Real.norm_eq_abs, mul_pow]
  rw [intervalIntegral.integral_of_le hT, intervalIntegral.integral_of_le hT,
    ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc]
  change (∫ t in K, (wt t * S.output f t)^2) ≤ (C*g)^2 * _
  calc
    _ ≤ ∫ t in K, C^2 * (S.output u t)^2 := by
      apply setIntegral_mono_on (weighted_mem hout).integrable_sq (ho.integrable_sq.integrableOn.const_mul _) hK
      intro t ht
      simpa [Real.norm_eq_abs, mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (hpoint t ht) 2
    _ = C^2 * ∫ t in K, (S.output u t)^2 := integral_const_mul _ _
    _ ≤ C^2 * ∫ t, (S.output u t)^2 := by
      exact mul_le_mul_of_nonneg_left (setIntegral_le_integral ho.integrable_sq (ae_of_all _ fun t => sq_nonneg _)) (sq_nonneg _)
    _ ≤ C^2 * (g^2 * ∫ t, u t ^ 2) := mul_le_mul_of_nonneg_left (gain_integral S hg hu) (sq_nonneg _)
    _ = _ := by rw [heqin, mul_pow, mul_assoc]

end JFI180
