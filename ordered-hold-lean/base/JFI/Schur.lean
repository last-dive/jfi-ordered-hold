import JFI.Model

open Set MeasureTheory Filter
open scoped ENNReal
noncomputable section
namespace JFI

/-- Cauchy–Schwarz in squared form.  The factorization is needed only almost
    everywhere, so null sets where an input weight vanishes do not matter. -/
private theorem schur_cauchy {A B H : ℝ → ℝ≥0∞}
    (hA : AEMeasurable A volume) (hB : AEMeasurable B volume)
    (h : ∀ᵐ x ∂volume, H x ^ 2 = A x * B x) :
    (∫⁻ x, H x) ^ 2 ≤ (∫⁻ x, A x) * ∫⁻ x, B x := by
  let r : ℝ := (2 : ℝ)⁻¹
  have hr : 0 ≤ r := by positivity
  have hs (a : ℝ≥0∞) : (a ^ (2 : ℕ)) ^ r = a :=
    ENNReal.pow_rpow_inv_natCast (n := 2) (by decide) a
  have ht (a : ℝ≥0∞) : (a ^ r) ^ (2 : ℕ) = a :=
    ENNReal.rpow_inv_natCast_pow (n := 2) (by decide) a
  have hI : (∫⁻ x, H x) = ∫⁻ x, A x ^ r * B x ^ r := by
    apply lintegral_congr_ae
    filter_upwards [h] with x hx
    rw [← ENNReal.mul_rpow_of_nonneg _ _ hr, ← hx, hs]
  have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq volume Real.HolderConjugate.two_two
    (hA.pow_const r) (hB.pow_const r)
  change (∫⁻ x, A x ^ r * B x ^ r) ≤
    (∫⁻ x, (A x ^ r) ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) *
    (∫⁻ x, (B x ^ r) ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) at hH
  simp only [ENNReal.rpow_two, ht, one_div] at hH
  rw [hI]
  exact (pow_le_pow_left' hH 2).trans_eq (by rw [mul_pow, ht, ht])

/-- Continuous weighted Schur test on Lebesgue space.  No common lower bound
    on `u` is required. Since no cancellation of `w` is used, it need not be
    positive or finite, and the input itself may be extended-valued. -/
theorem weighted_schur
    {W : ℝ × ℝ → ℝ≥0∞} {u w f : ℝ → ℝ≥0∞} {γ : ℝ≥0∞}
    (hW : Measurable W) (hu : Measurable u) (hw : Measurable w)
    (hf : AEMeasurable f volume)
    (hu0 : ∀ᵐ v ∂volume, u v ≠ 0) (hu_top : ∀ᵐ v ∂volume, u v ≠ ⊤)
    (row : ∀ᵐ t ∂volume, (∫⁻ v, W (t,v) * u v) ≤ γ * w t)
    (col : ∀ᵐ v ∂volume, (∫⁻ t, W (t,v) * w t) ≤ γ * u v) :
    (∫⁻ t, (∫⁻ v, W (t,v) * f v)^2) ≤ γ^2 * ∫⁻ v, (f v)^2 := by
  let g := fun v => (u v)⁻¹ * f v ^ 2
  have hg : AEMeasurable g volume := hu.inv.aemeasurable.mul (hf.pow_const (2 : ℕ))
  have hcancel : ∀ᵐ v ∂volume, u v * g v = f v ^ 2 := by
    filter_upwards [hu0, hu_top] with v h0 htop
    exact ENNReal.mul_inv_cancel_left h0 htop
  have hC (t : ℝ) : (∫⁻ v, W (t,v) * f v)^2 ≤
      (∫⁻ v, W (t,v) * u v) * ∫⁻ v, W (t,v) * g v := by
    have hK := hW.comp (measurable_prodMk_left (x := t))
    apply schur_cauchy (hK.mul hu).aemeasurable (hK.aemeasurable.mul hg)
    filter_upwards [hcancel] with v hv
    change (W (t,v) * f v)^2 = (W (t,v) * u v) * (W (t,v) * g v)
    rw [mul_pow, ← hv, pow_two]
    ac_rfl
  calc
    _ ≤ ∫⁻ t, (γ * w t) * ∫⁻ v, W (t,v) * g v := by
      apply lintegral_mono_ae
      filter_upwards [row] with t ht
      exact (hC t).trans (by gcongr)
    _ = ∫⁻ t, ∫⁻ v, γ * (W (t,v) * w t) * g v := by
      apply lintegral_congr
      intro t
      have hKg : AEMeasurable (fun v => W (t,v) * g v) volume :=
        (hW.comp (measurable_prodMk_left (x := t))).aemeasurable.mul hg
      rw [← lintegral_const_mul'' (γ * w t) hKg]
      apply lintegral_congr
      intro v
      ac_rfl
    _ = ∫⁻ v, ∫⁻ t, γ * (W (t,v) * w t) * g v := by
      apply lintegral_lintegral_swap
      exact ((measurable_const.mul (hW.mul (hw.comp measurable_fst))).aemeasurable).mul hg.comp_snd
    _ ≤ ∫⁻ v, γ^2 * f v ^ 2 := by
      apply lintegral_mono_ae
      filter_upwards [col, hcancel] with v hv hcan
      have hK : Measurable (fun t => W (t,v) * w t) :=
        (hW.comp (measurable_prodMk_right (y := v))).mul hw
      have hγK : Measurable (fun t => γ * (W (t,v) * w t)) := measurable_const.mul hK
      rw [lintegral_mul_const (g v) hγK, lintegral_const_mul γ hK]
      calc
        _ ≤ (γ * (γ * u v)) * g v := by gcongr
        _ = γ ^ 2 * f v ^ 2 := by rw [← hcan, pow_two]; ac_rfl
    _ = _ := lintegral_const_mul'' _ (hf.pow_const (2 : ℕ))

end JFI
