import WeightedAB.Model
import JFI.Periodic
import JFI.Lower

/-! Finite-cell energy bookkeeping. The partition and train arguments are
adapted from the private lemmas in stage 19's `JFI/Lower.lean`. -/

open Set MeasureTheory Filter
open scoped ENNReal Topology
noncomputable section
namespace JFIWeighted

/-- Sum equal cell integrals over a finite half-open block. -/
theorem block {F : ℝ → ℝ≥0∞} {b h : ℝ} (hh : 0 ≤ h) (n : ℕ) (A : ℝ≥0∞)
    (hc : ∀ k : ℕ, k < n → ∫⁻ x in Ico 0 h, F (x+(b+k*h)) = A) :
    ∫⁻ t in Ico b (b+n*h), F t = n*A := by
  induction n with
  | zero => simp
  | succ n ih =>
    let u := b+n*h
    have hu : b ≤ u := le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hh)
    have he : b+(n+1:ℕ)*h = h+u := by dsimp [u]; push_cast; ring
    have hm := (measurePreserving_add_right volume u).setLIntegral_comp_emb
      (MeasurableEquiv.addRight u).measurableEmbedding F (Ico 0 h)
    rw [image_add_const_Ico, zero_add] at hm
    rw [he, ← Ico_union_Ico_eq_Ico hu (le_add_of_nonneg_left hh),
      lintegral_union measurableSet_Ico Ico_disjoint_Ico_same, ← hm]
    rw [hc n (Nat.lt_succ_self n), ih (fun k hk => hc k (Nat.lt_succ_of_lt hk))]
    simp [add_mul]

/-- Squared energy of one input cell. -/
def mass (h : ℝ) (φ : ℝ → ℝ) : ℝ≥0∞ := ∫⁻ x in Ico 0 h, ‖φ x‖ₑ ^ 2

open JFI JFI.Lower in
/-- Translation by whole periods and reflection on each cell preserve its energy. -/
theorem train_energy {h : ℝ} (hh : 0 < h) (φ : ℝ → ℝ) (n : ℕ) :
    energy (train h φ n) = n * mass h φ := by
  let s := Ico h (h+n*h)
  have hind (t : ℝ) : ‖train h φ n t‖ₑ ^ 2 = s.indicator (fun x => ‖per h φ x‖ₑ ^ 2) t := by
    by_cases ht : t ∈ s <;> simp [train, ← show s = Ico h (h+n*h) from rfl, ht]
  simp only [energy, hind, lintegral_indicator (show MeasurableSet s from measurableSet_Ico)]
  apply block hh.le
  intro k _
  calc
    _ = ∫⁻ x in Ico 0 h, ‖φ (h-x)‖ₑ ^ 2 := by
      apply setLIntegral_congr_fun measurableSet_Ico
      intro x hx
      dsimp only
      rw [show h+k*h = ((k+1 : ℕ):ℝ)*h by push_cast; ring,
        (per_periodic (φ := φ) hh).nat_mul (k+1) x, per, phase_of_mem_Ico hh hx]
    _ = ∫⁻ x in Ioc 0 h, ‖φ x‖ₑ ^ 2 := by
      simpa only [image_const_sub_Ico, sub_self, sub_zero] using
        (volume.measurePreserving_sub_left h).setLIntegral_comp_emb
          (MeasurableEquiv.subLeft h).measurableEmbedding (fun x => ‖φ x‖ₑ ^ 2) (Ico 0 h)
    _ = _ := by unfold mass; rw [Measure.restrict_congr_set (μ := volume) Ico_ae_eq_Ioc]

variable {h : ℝ} {φ : ℝ → ℝ}

private theorem mass_eq_ofReal (hh : 0 < h) (hc : ContinuousOn φ (Icc 0 h)) :
    mass h φ = ENNReal.ofReal (∫ x in 0..h, (φ x)^2) := by
  have hi : IntervalIntegrable (fun x => (φ x)^2) volume 0 h := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hh.le]
    exact hc.pow 2
  rw [mass, Measure.restrict_congr_set (μ := volume) Ico_ae_eq_Ioc,
    intervalIntegral.integral_of_le hh.le, ofReal_integral_eq_lintegral_ofReal hi.1
      (ae_of_all _ fun x => sq_nonneg (φ x))]
  apply lintegral_congr
  intro x
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs, sq_abs]

theorem mass_ne_top (hh : 0 < h) (hc : ContinuousOn φ (Icc 0 h)) : mass h φ ≠ ⊤ := by
  rw [mass_eq_ofReal hh hc]
  exact ENNReal.ofReal_ne_top

theorem mass_real (hh : 0 < h) (hc : ContinuousOn φ (Icc 0 h)) :
    (mass h φ).toReal = ∫ x in 0..h, (φ x)^2 := by
  rw [mass_eq_ofReal hh hc, ENNReal.toReal_ofReal]
  exact intervalIntegral.integral_nonneg hh.le fun x _ => sq_nonneg (φ x)

theorem mass_norm (hh : 0 < h) (hc : ContinuousOn φ (Icc 0 h)) :
    (mass h φ).toReal = (cellNorm h φ)^2 := by
  rw [mass_real hh hc, cellNorm, Real.sq_sqrt]
  exact intervalIntegral.integral_nonneg hh.le fun x _ => sq_nonneg (φ x)

end JFIWeighted
