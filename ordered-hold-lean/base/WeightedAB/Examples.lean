import WeightedAB.Half
import WeightedAB.Ties

open Set MeasureTheory Filter
open scoped ENNReal Topology
noncomputable section
namespace JFIWeighted

/-- The physical L² class of the unit pulse on a closed, bounded interval. -/
def intervalInput (a b : ℝ) : JFI.HalfL2 :=
  indicatorConstLp 2 (measurableSet_Icc (a := a) (b := b))
    (lt_of_le_of_lt (Measure.restrict_le_self (s := Ici (0:ℝ)) (Icc a b))
      isCompact_Icc.measure_lt_top).ne (1:ℝ)

theorem intervalInput_ae (a b : ℝ) :
    ⇑(intervalInput a b) =ᵐ[volume.restrict (Ici 0)] (Icc a b).indicator (fun _ => (1:ℝ)) :=
  indicatorConstLp_coeFn

private theorem pulse_one {a b s t : ℝ} (hs : 0 ≤ s) (ha : a ≤ s) (hb : t ≤ b) :
    ⇑(intervalInput a b) =ᵐ[volume.restrict (Ioc s t)] fun _ => (1:ℝ) := by
  have sub : Ioc s t ⊆ Ici 0 := fun _ hx => hs.trans hx.1.le
  filter_upwards [ae_restrict_of_ae_restrict_of_subset sub (intervalInput_ae a b),
    ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := s) (b := t))] with v hv hv'
  exact hv.trans (indicator_of_mem (show v ∈ Icc a b from ⟨ha.trans hv'.1.le, hv'.2.trans hb⟩) _)

private theorem signed_raw_pulse {h d a b s t : ℝ} (S : JFI.Schedule h d)
    (hw : S.window t = Ioc s t) (hst : s ≤ t) (hs : 0 ≤ s) (ha : a ≤ s) (hb : t ≤ b) :
    -raw 1 S (intervalInput a b) t = 1 - Real.exp (t-s) := by
  rw [raw, hw]
  have eq : (∫ v in Ioc s t, Real.exp (1*(t-v)) * intervalInput a b v) =
      ∫ v in s..t, Real.exp (t-v) := by
    rw [intervalIntegral.integral_of_le hst]
    apply integral_congr_ae
    filter_upwards [pulse_one hs ha hb] with v hv
    simp only [hv, one_mul, mul_one]
  rw [eq, intervalIntegral.integral_comp_sub_left, integral_exp, sub_self, Real.exp_zero]
  ring

def unitSchedule : JFI.Schedule 1 0 := JFI.uniform 1 0 (by norm_num) le_rfl

private theorem unit_window {t : ℝ} (ht : t ∈ Ioo 1 2) : unitSchedule.window t = Ioc 1 t := by
  have hm : t ∈ Ico (unitSchedule.a 0) (unitSchedule.a (0+1)) := by
    norm_num [unitSchedule, JFI.uniform]
    exact ⟨ht.1.le, ht.2⟩
  simpa [unitSchedule, JFI.uniform] using unitSchedule.window_holding 0 hm

private theorem unit_sub : Ioo (1:ℝ) 2 ⊆ Ici 0 := fun _ ht => (zero_le_one.trans ht.1.le)

theorem unit_input_norm : ‖intervalInput 1 2‖ = 1 := by
  have sub : Icc (1:ℝ) 2 ⊆ Ici 0 := fun _ hx => zero_le_one.trans hx.1
  rw [intervalInput, norm_indicatorConstLp (by norm_num) (by norm_num), measureReal_def,
    Measure.restrict_apply measurableSet_Icc, inter_eq_left.mpr sub, Real.volume_Icc]
  norm_num

theorem unit_unweighted_action :
    ⇑(JFI.halfLink (by norm_num) le_rfl unitSchedule (intervalInput 1 2))
      =ᵐ[volume.restrict (Ioo 1 2)] fun t => 1-t := by
  filter_upwards [ae_restrict_of_ae_restrict_of_subset unit_sub
    (JFI.halfLink_ae (by norm_num) le_rfl unitSchedule (intervalInput 1 2)),
    ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := (1:ℝ)) (b := 2))] with t ht hm
  change _ = -unitSchedule.output (intervalInput 1 2) t at ht
  rw [ht, JFI.Schedule.output, unit_window hm,
    integral_congr_ae (pulse_one zero_le_one (le_refl 1) hm.2.le),
    ← intervalIntegral.integral_of_le hm.1.le, intervalIntegral.integral_const]
  simp

theorem unit_weighted_action :
    ⇑(weightedHalfLink (by norm_num) le_rfl (show (0:ℝ) ≤ 1 by norm_num) unitSchedule
      (intervalInput 1 2)) =ᵐ[volume.restrict (Ioo 1 2)] fun t => 1-Real.exp (t-1) := by
  filter_upwards [ae_restrict_of_ae_restrict_of_subset unit_sub
    (half_ae (by norm_num) le_rfl zero_le_one unitSchedule (intervalInput 1 2)),
    ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := (1:ℝ)) (b := 2))] with t ht hm
  exact ht.trans (signed_raw_pulse unitSchedule (unit_window hm) hm.1.le zero_le_one le_rfl hm.2.le)

/-- A quantitative lower check on the actual operator norm. On the trailing half of
    the test cell the magnitude of the response is at least `exp (1/2) - 1`. -/
theorem unit_norm_lower :
    (Real.exp (1/2) - 1) * Real.sqrt (1/2) ≤
      ‖weightedHalfLink (by norm_num) le_rfl zero_le_one unitSchedule‖ := by
  let T := weightedHalfLink (by norm_num) le_rfl zero_le_one unitSchedule
  let μ := volume.restrict (Ici (0:ℝ))
  let D := Ioo (3/2:ℝ) 2
  have hDm : MeasurableSet D := measurableSet_Ioo
  have Dsub : D ⊆ Ioo (1:ℝ) 2 := fun _ ht => ⟨(by norm_num : (1:ℝ) < 3/2).trans ht.1,ht.2⟩
  have Dnn : D ⊆ Ici (0:ℝ) := fun _ ht => zero_le_one.trans (Dsub ht).1.le
  have vol : μ D = ENNReal.ofReal (1/2) := by
    rw [Measure.restrict_apply hDm, inter_eq_left.mpr Dnn]
    norm_num [D, Real.volume_Ioo]
  have hfin : μ D ≠ ∞ := vol ▸ ENNReal.ofReal_ne_top
  let c := Real.exp (1/2) - 1
  have hc : 0 ≤ c := sub_nonneg.mpr (Real.one_le_exp (by norm_num))
  let g : JFI.HalfL2 := indicatorConstLp 2 hDm hfin c
  have hg : ⇑g =ᵐ[μ] D.indicator (fun _ => c) := indicatorConstLp_coeFn
  have hgNorm : ‖g‖ = c * Real.sqrt (1/2) := by
    rw [norm_indicatorConstLp (by norm_num) (by norm_num), measureReal_def, vol,
      Real.norm_of_nonneg hc, Real.sqrt_eq_rpow]
    norm_num
  have hcomp : ‖g‖ ≤ ‖T (intervalInput 1 2)‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [hg, ae_restrict_of_ae (μ := volume) (s := Ici 0)
      (ae_imp_of_ae_restrict unit_weighted_action)] with t hgt ht
    rw [hgt]
    by_cases htD : t ∈ D
    · have hout : T (intervalInput 1 2) t = 1 - Real.exp (t-1) := ht (Dsub htD)
      rw [indicator_of_mem htD, hout, Real.norm_of_nonneg hc, Real.norm_eq_abs]
      have h := Real.exp_le_exp.mpr (show (1/2:ℝ) ≤ t-1 by linarith only [htD.1])
      exact le_trans (show c ≤ -(1 - Real.exp (t-1)) by dsimp [c]; linarith only [h]) (neg_le_abs _)
    · simp [indicator_of_notMem htD]
  rw [← hgNorm]
  exact hcomp.trans (by simpa [unit_input_norm] using T.le_opNorm (intervalInput 1 2))

/-- A positive-measure negative control: replacing the weight by one gives a different operator. -/
theorem unit_weighted_ne_unweighted :
    weightedHalfLink (by norm_num) le_rfl zero_le_one unitSchedule ≠
    JFI.halfLink (by norm_num) le_rfl unitSchedule := by
  intro he
  have hw := unit_weighted_action
  rw [he] at hw
  obtain ⟨t, ht, ht'⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (show volume (Ioo (1:ℝ) 2) ≠ 0 by norm_num [Real.volume_Ioo])
    (hw.symm.trans unit_unweighted_action)
  change 1 - Real.exp (t-1) = 1-t at ht'
  linarith only [ht', Real.add_one_lt_exp (sub_ne_zero.mpr ht.1.ne')]

theorem unit_norm_gap :
    0 < ‖weightedHalfLink (by norm_num) le_rfl zero_le_one unitSchedule -
      JFI.halfLink (by norm_num) le_rfl unitSchedule‖ :=
  norm_pos_iff.mpr (sub_ne_zero.mpr unit_weighted_ne_unweighted)

theorem ties_weighted_action :
    ⇑(weightedHalfLink (by norm_num) (by norm_num) zero_le_one ties (intervalInput 1 3))
      =ᵐ[volume.restrict (Ico (5/2) (27/10))] fun t => 1-Real.exp (t-9/4) := by
  have sub : Ico (5/2:ℝ) (27/10) ⊆ Ici 0 := fun _ hx => (by norm_num : (0:ℝ) ≤ 5/2).trans hx.1
  filter_upwards [ae_restrict_of_ae_restrict_of_subset sub
    (half_ae (by norm_num) (by norm_num) zero_le_one ties (intervalInput 1 3)),
    ae_restrict_mem (μ := volume) (measurableSet_Ico (a := (5/2:ℝ)) (b := 27/10))] with t ht hm
  exact ht.trans (signed_raw_pulse ties (ties_active hm) ((by norm_num : (9/4:ℝ) ≤ 5/2).trans hm.1)
    (by norm_num) (by norm_num) (hm.2.le.trans (by norm_num)))

theorem ties_weighted_before :
    ⇑(weightedHalfLink (by norm_num) (by norm_num) zero_le_one ties (intervalInput 1 3))
      =ᵐ[volume.restrict (Ico 0 (5/2))] fun _ => 0 := by
  have sub : Ico (0:ℝ) (5/2) ⊆ Ici 0 := fun _ hx => hx.1
  filter_upwards [ae_restrict_of_ae_restrict_of_subset sub
    (half_ae (by norm_num) (by norm_num) zero_le_one ties (intervalInput 1 3)),
    ae_restrict_mem (μ := volume) (measurableSet_Ico (a := (0:ℝ)) (b := 5/2))] with t ht hm
  have hb : t < ties.a 0 := by rw [ties_first_six 0 (by decide)]; exact hm.2
  simpa [raw, ties.window_before hb] using ht

end JFIWeighted
