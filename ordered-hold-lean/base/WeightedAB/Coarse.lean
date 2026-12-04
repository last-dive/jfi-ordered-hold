import WeightedAB.Model
import JFI.Sharp

open Set MeasureTheory Filter
open scoped ENNReal Topology
noncomputable section
namespace JFIWeighted

/-- Until the next application, the next deadline and the source gap jointly bound
    the age of every point in the current physical window. -/
theorem age_le_of_mem_window {h d t v : ℝ} (S : JFI.Schedule h d) (hv : v ∈ S.window t) :
    t-v ≤ h+d := by
  obtain ⟨k, _, ht, hsv, _⟩ := hv
  linarith [S.deadline (k+1), S.gap k]

/-- The constant exponential majorant acts on the absolute input, before any
    cancellation in the actual integral. -/
theorem norm_raw_le {h d α : ℝ} (S : JFI.Schedule h d) (ha : 0 ≤ α)
    {f : ℝ → ℝ} (hf : MemLp f 2 volume) (t : ℝ) :
    ‖raw α S f t‖ ≤ Real.exp (α*(h+d)) * S.output (fun v => ‖f v‖) t := by
  rw [raw, JFI.Schedule.output, ← integral_const_mul]
  apply norm_integral_le_of_norm_le ((S.integrableOn_window hf t).norm.const_mul _)
  filter_upwards [ae_restrict_mem (S.window_meas t)] with v hv
  rw [norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (age_le_of_mem_window S hv) ha)) (norm_nonneg _)

theorem coarse_gain {h d α c : ℝ} (S : JFI.Schedule h d) (ha : 0 ≤ α) (hc : JFI.IsGain S c) :
    WGain α S (Real.exp (α*(h+d))*c) := by
  let K := Real.exp (α*(h+d))
  have hK : 0 ≤ K := (Real.exp_pos _).le
  refine ⟨mul_nonneg hK hc.1, fun f hf => ?_⟩
  let g := fun v => ‖f v‖
  have he (t : ℝ) : ‖raw α S f t‖ₑ ≤ ENNReal.ofReal K * ‖S.output g t‖ₑ := by
    rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul hK]
    exact ENNReal.ofReal_le_ofReal ((norm_raw_le S ha hf t).trans
      (mul_le_mul_of_nonneg_left (le_abs_self _) hK))
  have heg : JFI.energy g = JFI.energy f := by simp [g, JFI.energy]
  calc
    JFI.energy (raw α S f) ≤ ∫⁻ t, ENNReal.ofReal K ^ 2 * ‖S.output g t‖ₑ ^ 2 := by
      apply lintegral_mono; intro t
      simpa only [mul_pow] using pow_le_pow_left' (he t) 2
    _ = ENNReal.ofReal K ^ 2 * JFI.energy (S.output g) := lintegral_const_mul' _ _ (by finiteness)
    _ ≤ ENNReal.ofReal K ^ 2 * (ENNReal.ofReal c ^ 2 * JFI.energy g) :=
      mul_le_mul_right (hc.2 g hf.norm) _
    _ = ENNReal.ofReal (K*c) ^ 2 * JFI.energy f := by rw [heg, ENNReal.ofReal_mul hK, mul_pow, mul_assoc]

/-- Phase I supplies only a finite unweighted witness, not a weighted norm formula. -/
theorem exists_gain {h d α : ℝ} (hh : 0<h) (hd : 0≤d) (ha : 0≤α) (S : JFI.Schedule h d) :
    ∃ c, WGain α S c :=
  ⟨_, coarse_gain S ha ((JFI.two_sided hh hd (JFI.sharpRoot_spec hh hd)).1 S)⟩

end JFIWeighted
