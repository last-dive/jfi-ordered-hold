import Riccati.CellBoundary

open Set MeasureTheory Filter JFIWeighted
open scoped Topology
noncomputable section
namespace JFIC

variable {h d α b : ℝ} {f : ℝ → ℝ}

/-- Differentiate only at continuity points of the reflected, periodically extended input. -/
theorem wprim_hasDerivAt_of_continuousAt (hh : 0 < h) (hc : ContinuousOn f (Icc 0 h))
    {L : ℝ} (hp : ContinuousAt (JFI.per h f) L) :
    HasDerivAt (wprim h α f) (α*wprim h α f L + JFI.per h f L) L := by
  let F := fun t => Real.exp (-(α*t)) * JFI.per h f t
  have hi (a b : ℝ) : IntervalIntegrable F volume a b :=
    (JFI.per_intervalIntegrable hh hc a b).continuousOn_mul (by fun_prop)
  have hm : StronglyMeasurableAtFilter F (𝓝 L) :=
    ⟨Ioc (L-1) (L+1), Ioc_mem_nhds (by linarith) (by linarith),
      (hi (L-1) (L+1)).1.aestronglyMeasurable⟩
  have hF : ContinuousAt F L := ContinuousAt.mul (by fun_prop) hp
  have hI := intervalIntegral.integral_hasDerivAt_right (hi 0 L) hm hF
  have hex := ((hasDerivAt_id L).const_mul α).exp
  have hD := hex.mul hI
  apply HasDerivAt.congr_of_eventuallyEq _ (Eventually.of_forall (wprim_factor h α f))
  apply hD.congr_deriv
  simp only [id_eq, F, wprim_factor, Real.exp_neg, mul_one]
  field_simp

/-- On the *open* nth period the phase is affine; the value at either seam is irrelevant. -/
theorem per_chart (hh : 0 < h) (n : ℕ) {t : ℝ}
    (ht : t - (n:ℝ)*h ∈ Ioo 0 h) : JFI.per h f t = f (h-(t-(n:ℝ)*h)) := by
  have shift := (JFI.per_periodic (φ := f) hh).nsmul n (t-(n:ℝ)*h)
  rw [nsmul_eq_mul, sub_add_cancel] at shift
  rw [shift, JFI.per, JFI.phase_of_mem_Ico hh ⟨ht.1.le, ht.2⟩]

theorem per_chart_continuous (hh : 0 < h) (hc : ContinuousOn f (Icc 0 h))
    (n : ℕ) {L : ℝ} (hL : L - (n:ℝ)*h ∈ Ioo 0 h) : ContinuousAt (JFI.per h f) L := by
  have hfr : ContinuousAt f (h-(L-(n:ℝ)*h)) :=
    hc.continuousAt (Icc_mem_nhds (by linarith [hL.2]) (by linarith [hL.1]))
  have hc' : ContinuousAt (fun t : ℝ => f (h-(t-(n:ℝ)*h))) L := hfr.comp (f := fun t : ℝ => h-(t-(n:ℝ)*h)) (by fun_prop)
  apply hc'.congr
  filter_upwards [(isOpen_Ioo.mem_nhds hL |> (continuousAt_id.sub continuousAt_const).preimage_mem_nhds)] with t ht
  exact (per_chart hh n ht).symm

private theorem cell_chart_deriv (hh : 0 < h) (hb : 0 < b) (hf : Good h f)
    (he : ∀ x ∈ Icc 0 h, cell h d α f x = b*f x) (n : ℕ) {x : ℝ}
    (hx : x ∈ Ioo 0 h) (hs : d+x-(n:ℝ)*h ∈ Ioo 0 h) :
    HasDerivAt f (α*f x + b⁻¹*f (h-(d+x-(n:ℝ)*h))) x := by
  have hW := wprim_hasDerivAt_of_continuousAt (α := α) hh hf.cont (per_chart_continuous hh hf.cont n hs)
  have hd' : HasDerivAt (fun t : ℝ => d+t) 1 x := by simpa using (hasDerivAt_id x).const_add d
  have hD := (hW.comp x hd').const_mul b⁻¹
  apply HasDerivAt.congr_of_eventuallyEq _ ?eqn
  case eqn =>
    change f =ᶠ[𝓝 x] fun t => b⁻¹ * cell h d α f t
    filter_upwards [Icc_mem_nhds hx.1 hx.2] with t ht
    rw [he t ht, inv_mul_cancel_left₀ hb.ne']
  apply hD.congr_deriv
  rw [← cell, he x ⟨hx.1.le, hx.2.le⟩, per_chart hh n hs]
  field_simp

/-- Reflection laws on the two genuine open subcells and their common endpoint functional. -/
theorem cell_data {h d α b : ℝ} (hh : 0 < h) (hd : 0 ≤ d) (hb : 0 < b)
    {f : ℝ → ℝ} (hf : JFIWeighted.Good h f)
    (he : ∀ x ∈ Icc 0 h, JFIWeighted.cell h d α f x = b*f x) :
    Reflects f α b⁻¹ 0 (cut h d) ∧ Reflects f α b⁻¹ (cut h d) h ∧
    f h - f 0 = E h d α * f (cut h d) := by
  obtain ⟨hr0, hrh⟩ := cell_remLen_mem hh hd
  unfold remLen at hr0 hrh
  refine ⟨?_, ?_, cell_boundary hh hd hb hf he⟩
  · intro x hx
    obtain ⟨hx0,hxc⟩ := hx
    unfold cut remLen at hxc ⊢
    have H := cell_chart_deriv hh hb hf he (JFI.turns h d) (x := x)
      ⟨hx0, by linarith⟩ ⟨by linarith, by linarith⟩
    rwa [show h-(d+x-(JFI.turns h d:ℝ)*h) = 0+(h-(d-(JFI.turns h d:ℝ)*h))-x by ring] at H
  · intro x hx
    obtain ⟨hcx,hxh⟩ := hx
    unfold cut remLen at hcx ⊢
    have H := cell_chart_deriv hh hb hf he (JFI.turns h d + 1) (x := x)
      ⟨by linarith, hxh⟩ ⟨by push_cast; linarith, by push_cast; linarith⟩
    rwa [show h-(d+x-((JFI.turns h d + 1 : ℕ):ℝ)*h) = (h-(d-(JFI.turns h d:ℝ)*h))+h-x by
      push_cast; ring] at H

end JFIC
