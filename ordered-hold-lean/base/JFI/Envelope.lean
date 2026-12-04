import JFI.Grid
import JFI.Schur
import JFI.Window

open Set MeasureTheory Filter
open scoped ENNReal Topology
noncomputable section
namespace JFI

variable {h d γ : ℝ}

/-- Positive envelope in the translated output coordinate x=t-d. We close the
    lower endpoint to obtain the exact support equivalence for the column. -/
def envelope (G : Grid h) (d : ℝ) (p : ℝ × ℝ) : ℝ≥0∞ :=
  if G.left p.1 ≤ p.2 ∧ p.2 ≤ p.1+d then 1 else 0

private theorem envelope_meas (G : Grid h) (d : ℝ) : Measurable (envelope G d) :=
  Measurable.ite ((measurableSet_le (G.measurable_left.comp measurable_fst) measurable_snd).inter
    (measurableSet_le measurable_snd (measurable_fst.add_const d))) measurable_const measurable_const

private theorem envelope_row (G : Grid h) (d x : ℝ) (F : ℝ → ℝ≥0∞) :
    (∫⁻ v, envelope G d (x,v) * F v) = ∫⁻ v in Icc (G.left x) (x+d), F v := by
  rw [← lintegral_indicator measurableSet_Icc]; apply lintegral_congr; intro v
  by_cases q : G.left x ≤ v ∧ v ≤ x+d <;> simp [envelope, Set.indicator, mem_Icc, q]

private theorem envelope_col (G : Grid h) (d v : ℝ) (F : ℝ → ℝ≥0∞) :
    (∫⁻ x, envelope G d (x,v) * F x) = ∫⁻ x in Ico (v-d) (G.right v), F x := by
  rw [← lintegral_indicator measurableSet_Ico]; apply lintegral_congr; intro x
  have e : (G.left x ≤ v ∧ v ≤ x+d) ↔ v-d ≤ x ∧ x < G.right v := by
    rw [G.left_le_iff]; constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> first | assumption | linarith
  by_cases q : v-d ≤ x ∧ x < G.right v <;> simp [envelope, Set.indicator, mem_Ico, e, q]

private theorem ofReal_lintegral_Ioc {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (fi : IntervalIntegrable f volume a b) (fpos : ∀ x, 0 ≤ f x) :
    (∫⁻ x in Ioc a b, ENNReal.ofReal (f x)) = ENNReal.ofReal (∫ x in a..b, f x) := by
  rw [intervalIntegral.integral_of_le hab]
  exact (ofReal_integral_eq_lintegral_ofReal fi.1 (ae_of_all _ fpos)).symm

/-- Turn two real integral estimates on the grid into a rigorous estimate for
    the actual (signed-input) packet operator, including the startup truncation. -/
theorem schedule_gain_of_packing (S : Schedule h d) (G : Grid h) (P : Profile h d γ)
    (hd : 0 ≤ d) (hg : 0 ≤ γ)
    (hs : ∀ t, S.window t ⊆ Ioc (G.left (t-d)) t)
    (rowI : ∀ x, IntervalIntegrable (G.iWeight P.φ) volume (G.left x) (x+d))
    (colI : ∀ v, IntervalIntegrable (G.oWeight P.φ) volume (v-d) (G.right v))
    (row : ∀ x, (∫ v in G.left x..x+d, G.iWeight P.φ v) ≤ γ * G.oWeight P.φ x)
    (col : ∀ v, (∫ x in v-d..G.right v, G.oWeight P.φ x) ≤ γ * G.iWeight P.φ v) : IsGain S γ := by
  refine ⟨hg,fun f hf => ?_⟩
  let U (v : ℝ) := ENNReal.ofReal (G.iWeight P.φ v)
  let V (x : ℝ) := ENNReal.ofReal (G.oWeight P.φ x)
  have op (x : ℝ) : 0 ≤ G.oWeight P.φ x := P.nonneg _ (G.left_dist_mem x)
  have ip (v : ℝ) : 0 ≤ G.iWeight P.φ v := (G.iWeight_pos P v).le
  have R (x : ℝ) : (∫⁻ v, envelope G d (x,v) * U v) ≤ ENNReal.ofReal γ * V x := by
    dsimp only [U]
    rw [envelope_row, ← Measure.restrict_congr_set (Ioc_ae_eq_Icc (μ := volume)),
      ofReal_lintegral_Ioc (a := G.left x) (b := x+d) (le_trans (G.here x).1 (by linarith)) (rowI x) ip]
    simpa [V, ENNReal.ofReal_mul hg] using ENNReal.ofReal_le_ofReal (row x)
  have C (v : ℝ) : (∫⁻ x, envelope G d (x,v) * V x) ≤ ENNReal.ofReal γ * U v := by
    dsimp only [V]
    rw [envelope_col, Measure.restrict_congr_set (Ico_ae_eq_Icc (μ := volume)),
      ← Measure.restrict_congr_set (Ioc_ae_eq_Icc (μ := volume)),
      ofReal_lintegral_Ioc (a := v-d) (b := G.right v) (le_trans (by linarith : v-d ≤ v) (G.here v).2.le) (colI v) op]
    simpa [U, ENNReal.ofReal_mul hg] using ENNReal.ofReal_le_ofReal (col v)
  have bound := weighted_schur (envelope_meas G d) ((G.measurable_iWeight P.cont).ennreal_ofReal)
    ((G.measurable_oWeight P.cont).ennreal_ofReal) hf.1.enorm
    (ae_of_all _ (fun v => (ENNReal.ofReal_pos.mpr (G.iWeight_pos P v)).ne'))
    (ae_of_all _ (fun _ => ENNReal.ofReal_ne_top)) (ae_of_all _ R) (ae_of_all _ C)
  apply le_trans _ bound
  rw [energy, ← lintegral_add_right_eq_self (fun t => ‖S.output f t‖ₑ ^ 2) d]
  apply lintegral_mono; intro x
  apply pow_le_pow_left'; rw [envelope_row]
  refine (enorm_integral_le_lintegral_enorm f).trans (lintegral_mono_set ?_)
  simpa only [add_sub_cancel_right] using (hs (x+d)).trans Ioc_subset_Icc_self

end JFI
