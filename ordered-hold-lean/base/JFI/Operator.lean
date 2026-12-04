import JFI.Model
import JFI.Window

open Set MeasureTheory Filter
open scoped ENNReal
noncomputable section
namespace JFI

/-- The real Hilbert space of finite-energy signals modulo a.e. equality. -/
abbrev SignalL2 := Lp ℝ 2 (volume : Measure ℝ)

theorem energy_eq_eLpNorm_sq (f : ℝ → ℝ) : energy f = eLpNorm f 2 volume ^ 2 := by
  simpa [energy, ENNReal.rpow_two] using
    (eLpNorm_nnreal_pow_eq_lintegral (f := f) (μ := volume) (p := 2) (by norm_num)).symm

/-- Taking the nonnegative square root loses no information, including at zero and infinity. -/
theorem energy_bound_iff (f g : ℝ → ℝ) (C : ℝ) :
    energy g ≤ ENNReal.ofReal C ^ 2 * energy f ↔
      eLpNorm g 2 volume ≤ ENNReal.ofReal C * eLpNorm f 2 volume := by
  rw [energy_eq_eLpNorm_sq, energy_eq_eLpNorm_sq, ← mul_pow,
    ENNReal.pow_le_pow_left_iff (by decide : 2 ≠ 0)]

variable {h d γ : ℝ} (S : Schedule h d)

theorem Schedule.window_volume_lt_top (t : ℝ) : volume (S.window t) < ∞ := by
  exact (measure_mono (S.window_nonnegative t)).trans_lt isCompact_Icc.measure_lt_top

theorem Schedule.integrableOn_window {f : ℝ → ℝ} (hf : MemLp f 2 volume) (t : ℝ) :
    IntegrableOn f (S.window t) := by
  have : IsFiniteMeasure (volume.restrict (S.window t)) :=
    isFiniteMeasure_restrict.mpr (S.window_volume_lt_top t).ne
  exact (hf.restrict (S.window t)).integrable (by norm_num)

theorem Schedule.output_add_L2 {f g : ℝ → ℝ} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    S.output (f + g) = S.output f + S.output g := by
  funext t
  exact integral_add (S.integrableOn_window hf t) (S.integrableOn_window hg t)

theorem Schedule.output_smul_L2 (c : ℝ) (f : ℝ → ℝ) :
    S.output (c • f) = c • S.output f := by
  funext t
  exact integral_smul c f

theorem Schedule.output_memLp (hg : IsGain S γ) {f : ℝ → ℝ} (hf : MemLp f 2 volume) :
    MemLp (S.output f) 2 volume :=
  ⟨S.output_aesm hf.1, ((energy_bound_iff _ _ _).mp (hg.2 _ hf)).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.2)⟩

private def Schedule.outputL (hg : IsGain S γ) : SignalL2 →ₗ[ℝ] SignalL2 where
  toFun f := (S.output_memLp hg (Lp.memLp f)).toLp (S.output f)
  map_add' f g := by
    apply Lp.ext
    apply (MemLp.coeFn_toLp _).trans
    rw [S.output_congr (Lp.coeFn_add f g), S.output_add_L2 (Lp.memLp f) (Lp.memLp g)]
    exact ((Lp.coeFn_add _ _).trans ((MemLp.coeFn_toLp _).add (MemLp.coeFn_toLp _))).symm
  map_smul' c f := by
    apply Lp.ext
    apply (MemLp.coeFn_toLp _).trans
    rw [S.output_congr (Lp.coeFn_smul c f), S.output_smul_L2]
    exact ((Lp.coeFn_smul c _).trans ((MemLp.coeFn_toLp _).const_smul c)).symm

private theorem Schedule.norm_outputL_iff (hg : IsGain S γ) {C : ℝ} (hC : 0 ≤ C) (f : SignalL2) :
    ‖S.outputL hg f‖ ≤ C * ‖f‖ ↔ energy (S.output f) ≤ ENNReal.ofReal C ^ 2 * energy f := by
  rw [energy_bound_iff, ← ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC (norm_nonneg f)),
    ENNReal.ofReal_mul hC, ofReal_norm, ofReal_norm, Lp.enorm_def f]
  change ‖(S.output_memLp hg (Lp.memLp f)).toLp (S.output f)‖ₑ ≤ _ ↔ _
  rw [Lp.enorm_toLp]

/-- The continuous linear realization of the actual packet-window integral on real L². -/
def Schedule.toOperator (hg : IsGain S γ) : SignalL2 →L[ℝ] SignalL2 :=
  (S.outputL hg).mkContinuous γ (fun f => (S.norm_outputL_iff hg hg.1 f).mpr (hg.2 f (Lp.memLp f)))

theorem Schedule.toOperator_ae (hg : IsGain S γ) (f : SignalL2) :
    ⇑(S.toOperator hg f) =ᵐ[volume] S.output f := (S.output_memLp hg (Lp.memLp f)).coeFn_toLp

/-- The gain witness is used only to prove boundedness, not to choose the map. -/
theorem Schedule.toOperator_independent (hg : IsGain S γ) {C : ℝ} (hC : IsGain S C) :
    S.toOperator hg = S.toOperator hC := by
  apply ContinuousLinearMap.ext
  intro f
  exact Lp.ext ((S.toOperator_ae hg f).trans (S.toOperator_ae hC f).symm)

theorem Schedule.norm_toOperator_le_iff (hg : IsGain S γ) {C : ℝ} (hC : 0 ≤ C) :
    ‖S.toOperator hg‖ ≤ C ↔ IsGain S C := by
  constructor
  · intro hb
    refine ⟨hC, fun f hf => ?_⟩
    let x : SignalL2 := hf.toLp f
    have hx : ⇑x =ᵐ[volume] f := hf.coeFn_toLp
    have he := (S.norm_outputL_iff hg hC x).mp ((S.toOperator hg).le_of_opNorm_le hb x)
    rw [S.output_congr hx, energy_eq_eLpNorm_sq (⇑x), eLpNorm_congr_ae hx,
      ← energy_eq_eLpNorm_sq] at he
    exact he
  · intro hb
    exact (S.toOperator hg).opNorm_le_bound hC (fun x => (S.norm_outputL_iff hg hC x).mpr (hb.2 x (Lp.memLp x)))

end JFI
