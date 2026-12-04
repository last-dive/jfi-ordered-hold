import Riccati.Branch

open Set Filter
open scoped Topology
noncomputable section
namespace JFIC

/-- The inverse is continuous on the whole finite travel interval, including the terminal point. -/
theorem recipAt_continuousOn {α p : ℝ} (ha : 0 < α) (hp : 0 < p) :
    ContinuousOn (recipAt α p) (Icc 0 (travel α p 0)) := by
  let f : Icc (0:ℝ) 1 → ℝ := fun y => travel α p y
  have hc : ContinuousOn (travel α p) (Icc 0 1) := fun _ hy =>
    (travel_hasStrictDerivAt ha hp hy).hasDerivAt.continuousAt.continuousWithinAt
  have hf : Continuous f := continuousOn_iff_continuous_domRestrict.mp hc
  have hi : Function.Injective f := fun x y h =>
    Subtype.ext ((travel_strictAnti ha hp).injOn x.property y.property h)
  let g : Icc (0:ℝ) (travel α p 0) → Icc (0:ℝ) 1 := fun t =>
    ⟨recipAt α p t, (recipAt_closed_spec ha hp t.property).1⟩
  have hfg : f ∘ g = Subtype.val := funext fun t => (recipAt_closed_spec ha hp t.property).2
  have hg : Continuous g := (hf.isClosedEmbedding hi).isInducing.continuous_iff.mpr
    (hfg ▸ continuous_subtype_val)
  exact continuousOn_iff_continuous_domRestrict.mpr (continuous_subtype_val.comp hg)

/-- The reciprocal solves the negative-speed ODE on the closed time chart. Using a within
 derivative is essential at time zero: `invFunOn` has no prescribed continuation outside. -/
theorem recipAt_hasDerivWithinAt {α p t : ℝ} (ha : 0 < α) (hp : 0 < p)
    (ht : t ∈ Icc 0 (travel α p 0)) :
    HasDerivWithinAt (recipAt α p) (-(2*α*recipAt α p t + p*(1+(recipAt α p t)^2)))
      (Icc 0 (travel α p 0)) t := by
  have hy := (recipAt_closed_spec ha hp ht).1
  have hpos : 0 < 2*α*recipAt α p t + p*(1+(recipAt α p t)^2) := by
    have := hy.1
    positivity
  have hn : -density α p (recipAt α p t) ≠ 0 := neg_ne_zero.mpr (inv_ne_zero hpos.ne')
  have hf := (travel_hasStrictDerivAt ha hp hy).hasDerivAt.hasFDerivAt_equiv hn
  have hg := recipAt_continuousOn ha hp t ht
  have hgu : Tendsto (recipAt α p) (𝓝[Icc 0 (travel α p 0)] t) (𝓝[univ] (recipAt α p t)) := by
    simpa only [nhdsWithin_univ] using hg.tendsto
  have he : ∀ᶠ x in 𝓝[Icc 0 (travel α p 0)] t, travel α p (recipAt α p x) = x := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (recipAt_closed_spec ha hp hx).2
  have hd : HasDerivWithinAt (recipAt α p) (-density α p (recipAt α p t))⁻¹
      (Icc 0 (travel α p 0)) t :=
    hf.hasFDerivWithinAt.of_local_left_inverse hgu ht he
  simpa [density] using hd

theorem recipAt_hasDerivAt {α p t : ℝ} (ha : 0 < α) (hp : 0 < p)
    (ht : t ∈ Ioo 0 (travel α p 0)) :
    HasDerivAt (recipAt α p) (-(2*α*recipAt α p t + p*(1+(recipAt α p t)^2))) t :=
  (recipAt_hasDerivWithinAt ha hp ⟨ht.1.le, ht.2.le⟩).hasDerivAt (Icc_mem_nhds ht.1 ht.2)

/-- In physical time (before evaluating at half-length), the reciprocal of the chart
 solves the positive Riccati equation, initially from one. -/
theorem physical_hasDerivWithinAt {α p t : ℝ} (ha : 0 < α) (hp : 0 < p)
    (ht : t ∈ Ico 0 (travel α p 0)) :
    HasDerivWithinAt (fun s => (recipAt α p s)⁻¹)
      (2*α*(recipAt α p t)⁻¹ + p*(1+((recipAt α p t)⁻¹)^2)) (Icc 0 (travel α p 0)) t := by
  have hn := (recipAt_before ha hp ht).1.1.ne'
  apply ((recipAt_hasDerivWithinAt ha hp ⟨ht.1, ht.2.le⟩).inv hn).congr_deriv
  field_simp [hn]
  ring

@[simp] theorem ratio_at_zero {α p : ℝ} (ha : 0 < α) (hp : 0 < p) : ratio α p 0 = 1 := by
  simp [ratio, branch_recip_zero ha hp]

theorem one_le_ratio_before {α p L : ℝ} (ha : 0 < α) (hp : 0 < p)
    (hL : L/2 ∈ Ico 0 (travel α p 0)) : 1 ≤ ratio α p L := by
  obtain ⟨hy, _⟩ := recipAt_before ha hp hL
  simpa [ratio] using (inv_le_inv₀ (by norm_num : (0:ℝ) < 1) hy.1).mpr hy.2

/-- In the model's length convention, the time argument of the physical ODE is `L/2`. -/
theorem ratio_hasDerivWithinAt {α p L : ℝ} (ha : 0 < α) (hp : 0 < p)
    (hL : L ∈ Ico 0 (2*travel α p 0)) :
    HasDerivWithinAt (ratio α p) (α*ratio α p L + (p/2)*(1+(ratio α p L)^2))
      (Icc 0 (2*travel α p 0)) L := by
  obtain ⟨hl, hu⟩ := hL
  have ho := physical_hasDerivWithinAt ha hp (show L/2 ∈ Ico 0 (travel α p 0) from ⟨by linarith, by linarith⟩)
  have hc := ho.comp L ((hasDerivAt_id L).div_const 2).hasDerivWithinAt
    (show MapsTo (fun x : ℝ => x/2) (Icc 0 (2*travel α p 0)) (Icc 0 (travel α p 0)) from
      fun x ⟨hx, hx'⟩ => ⟨by dsimp; linarith, by dsimp; linarith⟩)
  apply hc.congr_deriv
  unfold ratio
  ring

theorem ratio_hasDerivAt {α p L : ℝ} (ha : 0 < α) (hp : 0 < p)
    (hL : L ∈ Ioo 0 (2*travel α p 0)) :
    HasDerivAt (ratio α p) (α*ratio α p L + (p/2)*(1+(ratio α p L)^2)) L :=
  (ratio_hasDerivWithinAt ha hp ⟨hL.1.le, hL.2⟩).hasDerivAt (Icc_mem_nhds hL.1 hL.2)

/-- Blowup is a limit from the physical side, not the totalized real inverse at zero. -/
theorem physical_tendsto_atTop {α p : ℝ} (ha : 0 < α) (hp : 0 < p) :
    Tendsto (fun t => (recipAt α p t)⁻¹) (𝓝[<] (travel α p 0)) atTop := by
  have hT : 0 < travel α p 0 := by
    simpa using travel_strictAnti ha hp (show (0:ℝ) ∈ Icc 0 1 by simp)
      (show (1:ℝ) ∈ Icc 0 1 by simp) zero_lt_one
  have hmem : ∀ᶠ t in 𝓝[<] (travel α p 0), t ∈ Ico 0 (travel α p 0) :=
    ((eventually_gt_nhds hT).filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin |>.mono
      fun _ h => ⟨h.1.le, h.2⟩
  have hlim := (recipAt_continuousOn ha hp _ ⟨hT.le, le_rfl⟩).tendsto.mono_left
    (nhdsWithin_le_iff.mpr (hmem.mono fun _ h => ⟨h.1, h.2.le⟩))
  rw [recip_spec ha hp (show (0:ℝ) ∈ Icc 0 1 by simp) rfl] at hlim
  exact tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr
    ⟨hlim, hmem.mono fun _ ht => (recipAt_before ha hp ht).1.1⟩)

theorem ratio_tendsto_atTop {α p : ℝ} (ha : 0 < α) (hp : 0 < p) :
    Tendsto (ratio α p) (𝓝[<] (2*travel α p 0)) atTop := by
  apply (physical_tendsto_atTop ha hp).comp (f := fun L : ℝ => L/2)
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · simpa using ((continuous_id.div_const (2:ℝ)).continuousAt (x := 2*travel α p 0)).continuousWithinAt.tendsto
  · filter_upwards [self_mem_nhdsWithin] with x hx
    change x < 2*travel α p 0 at hx
    change x/2 < travel α p 0
    linarith

end JFIC
