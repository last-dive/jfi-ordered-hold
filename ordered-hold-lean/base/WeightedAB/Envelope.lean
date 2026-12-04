import WeightedAB.Model
import JFI.Grid
import JFI.Schur

/-! Weighted version of the translated window and Schur argument from phase I
(`JFI.Envelope`).  Unlike the phase-I indicator kernel, the envelope retains
`exp (α*(x+d-v))` in both its row and its column. -/

open Set MeasureTheory Filter
open scoped ENNReal Topology
noncomputable section
namespace JFIWeighted

variable {h d α c : ℝ}

/-- Grid envelope at translated output `x=t-d` and physical input `v`. -/
def envelope (G : JFI.Grid h) (d α : ℝ) (p : ℝ × ℝ) : ℝ≥0∞ :=
  if G.left p.1 ≤ p.2 ∧ p.2 ≤ p.1+d then ENNReal.ofReal (Real.exp (α*(p.1+d-p.2))) else 0

private theorem envelope_meas (G : JFI.Grid h) : Measurable (envelope G d α) := by
  apply Measurable.ite ((measurableSet_le (G.measurable_left.comp measurable_fst) measurable_snd).inter
    (measurableSet_le measurable_snd (measurable_fst.add_const d))) _ measurable_const
  fun_prop

private theorem envelope_row (G : JFI.Grid h) (x : ℝ) (F : ℝ → ℝ≥0∞) :
    (∫⁻ v, envelope G d α (x,v) * F v) = ∫⁻ v in Icc (G.left x) (x+d),
      ENNReal.ofReal (Real.exp (α*(x+d-v))) * F v := by
  rw [← lintegral_indicator measurableSet_Icc]; apply lintegral_congr; intro v
  by_cases q : G.left x ≤ v ∧ v ≤ x+d <;> simp [envelope, Set.indicator, mem_Icc, q]

private theorem envelope_col (G : JFI.Grid h) (v : ℝ) (F : ℝ → ℝ≥0∞) :
    (∫⁻ x, envelope G d α (x,v) * F x) = ∫⁻ x in Ico (v-d) (G.right v),
      ENNReal.ofReal (Real.exp (α*(x+d-v))) * F x := by
  rw [← lintegral_indicator measurableSet_Ico]; apply lintegral_congr; intro x
  have e : (G.left x ≤ v ∧ v ≤ x+d) ↔ v-d ≤ x ∧ x < G.right v := by
    rw [G.left_le_iff]; constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> first | assumption | linarith
  by_cases q : v-d ≤ x ∧ x < G.right v <;> simp [envelope, Set.indicator, mem_Ico, e, q]

private theorem lintegral_weight_Ioc {u w : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hi : IntervalIntegrable (fun z => u z * w z) volume a b)
    (hu : ∀ z, 0 ≤ u z) (hw : ∀ z, 0 ≤ w z) :
    (∫⁻ z in Ioc a b, ENNReal.ofReal (u z) * ENNReal.ofReal (w z)) =
      ENNReal.ofReal (∫ z in a..b, u z * w z) := by
  simp_rw [← ENNReal.ofReal_mul (hu _)]
  rw [intervalIntegral.integral_of_le hab]
  exact (ofReal_integral_eq_lintegral_ofReal hi.1 (ae_of_all _ fun z => mul_nonneg (hu z) (hw z))).symm

/-- The envelope dominates the norm of the actual integral even for signed inputs.
Startup needs only inclusion of the physical window, not equality. -/
theorem raw_le_envelope (S : JFI.Schedule h d) (G : JFI.Grid h)
    (hs : ∀ t, S.window t ⊆ Ioc (G.left (t-d)) t) (f : ℝ → ℝ) (x : ℝ) :
    ‖raw α S f (x+d)‖ₑ ≤ ∫⁻ v, envelope G d α (x,v) * ‖f v‖ₑ := by
  rw [envelope_row, raw]
  apply (enorm_integral_le_lintegral_enorm _).trans
  simp only [enorm_mul, Real.enorm_of_nonneg (Real.exp_nonneg _)]
  apply lintegral_mono_set
  simpa only [add_sub_cancel_right] using (hs (x+d)).trans Ioc_subset_Icc_self

/-- Two real weighted packing inequalities imply a gain for every actual window
contained in the translated grid envelope. -/
theorem schedule_gain_of_packing (S : JFI.Schedule h d) (G : JFI.Grid h) (hd : 0 ≤ d) (hc : 0 ≤ c)
    {φ : ℝ → ℝ} (cont : ContinuousOn φ (Icc 0 h)) (pos : ∀ z ∈ Icc 0 h, 0 < φ z)
    (hs : ∀ t, S.window t ⊆ Ioc (G.left (t-d)) t)
    (rowI : ∀ x, IntervalIntegrable (fun v => Real.exp (α*(x+d-v))*G.iWeight φ v)
      volume (G.left x) (x+d))
    (colI : ∀ v, IntervalIntegrable (fun x => Real.exp (α*(x+d-v))*G.oWeight φ x)
      volume (v-d) (G.right v))
    (row : ∀ x, (∫ v in G.left x..x+d, Real.exp (α*(x+d-v))*G.iWeight φ v) ≤ c * G.oWeight φ x)
    (col : ∀ v, (∫ x in v-d..G.right v, Real.exp (α*(x+d-v))*G.oWeight φ x) ≤ c * G.iWeight φ v) :
    WGain α S c := by
  refine ⟨hc, fun f hf => ?_⟩
  let U (v : ℝ) := ENNReal.ofReal (G.iWeight φ v)
  let V (x : ℝ) := ENNReal.ofReal (G.oWeight φ x)
  have op (x : ℝ) : 0 ≤ G.oWeight φ x := (pos _ (G.left_dist_mem x)).le
  have ip (v : ℝ) : 0 < G.iWeight φ v := pos _ (Ioc_subset_Icc_self (G.right_dist_mem v))
  have R (x : ℝ) : (∫⁻ v, envelope G d α (x,v) * U v) ≤ ENNReal.ofReal c * V x := by
    dsimp only [U]
    rw [envelope_row, ← Measure.restrict_congr_set (Ioc_ae_eq_Icc (μ := volume)),
      lintegral_weight_Ioc (a := G.left x) (b := x+d) (le_trans (G.here x).1 (by linarith)) (rowI x)
        (fun _ => Real.exp_nonneg _) (fun v => (ip v).le)]
    simpa [V, ENNReal.ofReal_mul hc] using ENNReal.ofReal_le_ofReal (row x)
  have C (v : ℝ) : (∫⁻ x, envelope G d α (x,v) * V x) ≤ ENNReal.ofReal c * U v := by
    dsimp only [V]
    rw [envelope_col, Measure.restrict_congr_set (Ico_ae_eq_Icc (μ := volume)),
      ← Measure.restrict_congr_set (Ioc_ae_eq_Icc (μ := volume)),
      lintegral_weight_Ioc (a := v-d) (b := G.right v) (le_trans (by linarith : v-d ≤ v) (G.here v).2.le) (colI v)
        (fun _ => Real.exp_nonneg _) op]
    simpa [U, ENNReal.ofReal_mul hc] using ENNReal.ofReal_le_ofReal (col v)
  have bound := JFI.weighted_schur (envelope_meas G) ((G.measurable_iWeight cont).ennreal_ofReal)
    ((G.measurable_oWeight cont).ennreal_ofReal) hf.1.enorm
    (ae_of_all _ fun v => (ENNReal.ofReal_pos.mpr (ip v)).ne')
    (ae_of_all _ fun _ => ENNReal.ofReal_ne_top) (ae_of_all _ R) (ae_of_all _ C)
  apply le_trans _ bound
  rw [JFI.energy, ← lintegral_add_right_eq_self (fun t => ‖raw α S f t‖ₑ ^ 2) d]
  exact lintegral_mono fun x => pow_le_pow_left' (raw_le_envelope S G hs f x) 2

end JFIWeighted
