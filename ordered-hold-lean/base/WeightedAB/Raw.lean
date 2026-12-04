import WeightedAB.Model

/-! Weighted analogues of the representative-level window lemmas from phase I
(`JFI.Window`, `JFI.Operator`, and `JFI.HalfSpace`). -/

open Set MeasureTheory Filter
open scoped ENNReal Topology
noncomputable section
namespace JFIWeighted

variable {h d : ℝ} (α : ℝ) (S : JFI.Schedule h d)

theorem raw_congr {f g : ℝ → ℝ} (hfg : f =ᵐ[volume] g) : raw α S f = raw α S g := by
  funext t
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae hfg] with v hv
  rw [hv]

theorem raw_zero_extend (f : ℝ → ℝ) : raw α S ((Ici 0).indicator f) = raw α S f := by
  funext t
  apply setIntegral_congr_fun (S.window_meas t)
  intro v hv
  exact congrArg (Real.exp (α * (t-v)) * ·)
    (indicator_of_mem (show v ∈ Ici 0 from (S.window_nonnegative t hv).1) f)

theorem raw_congr_half {f g : ℝ → ℝ} (hfg : f =ᵐ[volume.restrict (Ici 0)] g) :
    raw α S f = raw α S g := by
  rw [← raw_zero_extend α S f, ← raw_zero_extend α S g]
  exact raw_congr α S ((ae_eq_restrict_iff_indicator_ae_eq measurableSet_Ici).mp hfg)

/-- Integrate the measurable joint kernel after masking it by the physical window graph. -/
theorem raw_aesm {f : ℝ → ℝ} (hf : AEStronglyMeasurable f volume) :
    AEStronglyMeasurable (raw α S f) volume := by
  let T := {p : ℝ × ℝ | p.2 ∈ S.window p.1}
  let w := fun p : ℝ × ℝ => Real.exp (α * (p.1 - p.2))
  have hw : Continuous w := Real.continuous_exp.comp (continuous_const.mul (continuous_fst.sub continuous_snd))
  have hj : AEStronglyMeasurable (T.indicator (fun p => w p * f p.2)) (volume.prod volume) :=
    (hw.aestronglyMeasurable.mul hf.comp_snd).indicator S.measurable_graph
  have heq : raw α S f = fun t => ∫ v : ℝ, T.indicator (fun p => w p * f p.2) (t,v) := by
    funext t
    rw [raw, ← integral_indicator (S.window_meas t)]
    rfl
  rw [heq]
  exact hj.integral_prod_right'

/-- The exponential factor only needs to be bounded on the compact interval for this `t`. -/
theorem raw_integrable_window {f : ℝ → ℝ} (hf : MemLp f 2 volume) (t : ℝ) :
    IntegrableOn (fun v => Real.exp (α * (t-v)) * f v) (S.window t) := by
  have hw : Continuous (fun v : ℝ => Real.exp (α * (t-v))) := by fun_prop
  exact IntegrableOn.continuousOn_mul_of_subset hw.continuousOn (S.integrableOn_window hf t)
    isCompact_Icc (S.window_meas t) (S.window_nonnegative t)

theorem raw_add {f g : ℝ → ℝ} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    raw α S (f + g) = raw α S f + raw α S g := by
  funext t
  simpa only [raw, Pi.add_apply, mul_add] using
    (integral_add (raw_integrable_window α S hf t) (raw_integrable_window α S hg t))

theorem raw_smul (c : ℝ) (f : ℝ → ℝ) : raw α S (c • f) = c • raw α S f := by
  funext t
  simp only [raw, Pi.smul_apply, smul_eq_mul, mul_left_comm _ c, integral_const_mul]

theorem raw_before (f : ℝ → ℝ) {t : ℝ} (ht : t < S.a 0) : raw α S f t = 0 := by
  simp [raw, S.window_before ht]

theorem raw_of_neg (f : ℝ → ℝ) {t : ℝ} (ht : t < 0) : raw α S f t = 0 :=
  raw_before α S f (ht.trans_le (S.s0.trans (S.after 0)))

theorem raw_zero (f : ℝ → ℝ) : raw 0 S f = S.output f := by
  funext t
  simp [raw, JFI.Schedule.output]

theorem raw_active (f : ℝ → ℝ) (k : ℕ) {t : ℝ} (ht : t ∈ Ico (S.a k) (S.a (k+1))) :
    raw α S f t = ∫ v in S.s k..t, Real.exp (α*(t-v))*f v := by
  rw [raw, S.window_holding k ht, intervalIntegral.integral_of_le ((S.after k).trans ht.1)]

end JFIWeighted
