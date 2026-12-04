import Riccati.CellData

open Set JFIWeighted
noncomputable section
namespace JFIC

variable {h d α p : ℝ} {f : ℝ → ℝ}

/-- The endpoint functional detects the homogeneous exponential, even at `α = 0`. -/
theorem boundary_exp (h d α : ℝ) :
    Real.exp (α*h) - 1 - E h d α * Real.exp (α*cut h d) = -(Q h α (JFI.turns h d))⁻¹ := by
  let n := JFI.turns h d
  have term (j : ℕ) : Real.exp (α*((j:ℝ)*h)) = Real.exp (α*h)^j := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  have geom : Q h α n * (Real.exp (α*h)-1) = Real.exp (α*h)^(n+1)-1 := by
    simpa only [Q, term] using geom_sum_mul (Real.exp (α*h)) (n+1)
  have last : Real.exp (α*d) * Real.exp (α*cut h d) = Real.exp (α*h)^(n+1) := by
    rw [← Real.exp_add, ← Real.exp_nat_mul]; congr 1; unfold cut remLen n; push_cast; ring
  change _ - 1 - Real.exp (α*d) / Q h α n * _ = -(Q h α n)⁻¹
  field_simp [(cell_Q_pos h α n).ne']
  linear_combination geom - last

private theorem residual_deriv (hh : 0 < h) (hp : 0 < p) (hf : ContinuousOn f (Icc 0 h))
    (n : ℕ) {x : ℝ} (hs : d+x-(n:ℝ)*h ∈ Ioo 0 h)
    (hx : HasDerivAt f (α*f x + p*f (h-(d+x-(n:ℝ)*h))) x) :
    HasDerivAt (fun t => Real.exp (-(α*t)) * (p⁻¹*f t - cell h d α f t)) 0 x := by
  have hW := wprim_hasDerivAt_of_continuousAt (α := α) hh hf (per_chart_continuous hh hf n hs)
  have hd' : HasDerivAt (fun t : ℝ => d+t) 1 x := by simpa using (hasDerivAt_id x).const_add d
  have hC : HasDerivAt (cell h d α f) (α*cell h d α f x + f (h-(d+x-(n:ℝ)*h))) x := by
    unfold cell
    simpa only [Function.comp_def, per_chart hh n hs, mul_one] using hW.comp x hd'
  apply ((((hasDerivAt_id x).const_mul α).neg.exp).mul ((hx.const_mul p⁻¹).sub hC)).congr_deriv
  simp only [id_eq, mul_one, Pi.neg_apply, Pi.sub_apply]
  field_simp [hp.ne']
  ring

private theorem constant_on_chart {R : ℝ → ℝ} {a b x : ℝ} (hc : ContinuousOn R (Icc a b))
    (hd : ∀ t ∈ Ioo a b, HasDerivAt R 0 t) (hx : x ∈ Icc a b) : R x = R a := by
  rcases hx.1.eq_or_lt with rfl | hax
  · rfl
  obtain ⟨t, _, ht⟩ := exists_hasDerivAt_eq_slope R (fun _ => 0) hax
    (hc.mono (Icc_subset_Icc_right hx.2)) (fun t ht => hd t ⟨ht.1, ht.2.trans_le hx.2⟩)
  exact sub_eq_zero.mp ((div_eq_zero_iff.mp ht.symm).resolve_right (sub_ne_zero.mpr hax.ne'))

/-- Restore the lost integration constant from the two reflection laws and the endpoint law. -/
theorem recover_integral (hh : 0 < h) (hd : 0 ≤ d) (hp : 0 < p) (hf : ContinuousOn f (Icc 0 h))
    (hl : Reflects f α p 0 (cut h d)) (hr : Reflects f α p (cut h d) h)
    (hb : f h - f 0 = E h d α * f (cut h d)) :
    ∀ x ∈ Icc 0 h, cell h d α f x = p⁻¹ * f x := by
  let R := fun x => Real.exp (-(α*x)) * (p⁻¹*f x - cell h d α f x)
  have hc : ContinuousOn R (Icc 0 h) := by
    apply ContinuousOn.mul (by fun_prop)
    exact (continuousOn_const.mul hf).sub
      (((wprim_continuous hh hf).comp (continuous_const.add continuous_id)).continuousOn)
  obtain ⟨h0, hh'⟩ := cell_remLen_mem hh hd
  have hc0 : 0 ≤ cut h d := sub_nonneg.mpr hh'.le
  have hch : cut h d ≤ h := sub_le_self _ h0
  have left (x) (hx : x ∈ Icc 0 (cut h d)) : R x = R 0 := by
    apply constant_on_chart (hc.mono (Icc_subset_Icc_right hch)) _ hx
    intro t ht
    have H := hl t ht
    obtain ⟨ht0, htc⟩ := ht
    unfold cut remLen at htc
    unfold remLen at h0 hh'
    apply residual_deriv hh hp hf (JFI.turns h d) ⟨by linarith, by linarith⟩
    rwa [show 0 + cut h d - t = h-(d+t-(JFI.turns h d:ℝ)*h) by unfold cut remLen; ring] at H
  have right (x) (hx : x ∈ Icc (cut h d) h) : R x = R (cut h d) := by
    apply constant_on_chart (hc.mono (Icc_subset_Icc_left hc0)) _ hx
    intro t ht
    have H := hr t ht
    obtain ⟨hct, hth⟩ := ht
    unfold cut remLen at hct
    unfold remLen at h0 hh'
    apply residual_deriv hh hp hf (JFI.turns h d + 1) ⟨by push_cast; linarith, by push_cast; linarith⟩
    rwa [show cut h d + h - t = h-(d+t-((JFI.turns h d + 1 : ℕ):ℝ)*h) by
      unfold cut remLen; push_cast; ring] at H
  have profile (x) (hx : x ∈ Icc 0 h) :
      p⁻¹*f x - cell h d α f x = R 0 * Real.exp (α*x) := by
    have H : R x = R 0 := by
      rcases le_total x (cut h d) with hxc | hcx
      · exact left x ⟨hx.1, hxc⟩
      · exact (right x ⟨hcx, hx.2⟩).trans (left _ ⟨hc0, le_rfl⟩)
    change Real.exp (-(α*x)) * _ = _ at H
    rwa [Real.exp_neg, inv_mul_eq_iff_eq_mul₀ (Real.exp_ne_zero _), mul_comm (Real.exp _)] at H
  have H0 := profile 0 ⟨le_rfl, hh.le⟩
  simp only [mul_zero, Real.exp_zero, mul_one] at H0
  have H : R 0 * (Real.exp (α*h) - 1 - E h d α * Real.exp (α*cut h d)) = 0 := by
    linear_combination -(profile h ⟨hh.le, le_rfl⟩) + H0 + E h d α * (profile _ ⟨hc0, hch⟩) +
      p⁻¹ * hb - boundary_cell (α := α) (d := d) hh hf
  rw [boundary_exp] at H
  have hz := (mul_eq_zero.mp H).resolve_right (neg_ne_zero.mpr (inv_ne_zero (cell_Q_pos h α _).ne'))
  intro x hx
  have := profile x hx
  rwa [hz, zero_mul, sub_eq_zero, eq_comm] at this

end JFIC
