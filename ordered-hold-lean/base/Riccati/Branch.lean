import Riccati.Model

open Set MeasureTheory Filter
open scoped Topology
noncomputable section
namespace JFIC

private theorem speed_pos {α p w : ℝ} (ha : 0 < α) (hp : 0 < p) (hw : 0 ≤ w) :
    0 < 2*α*w + p*(1+w^2) := by positivity

private theorem density_contAt {α p w : ℝ} (ha : 0 < α) (hp : 0 < p) (hw : 0 ≤ w) :
    ContinuousAt (density α p) w := by
  unfold density
  exact ContinuousAt.inv₀ (by fun_prop) (speed_pos ha hp hw).ne'

/-- Lower endpoint FTC; includes both endpoints of the regular reciprocal chart. -/
theorem travel_hasStrictDerivAt {α p y : ℝ} (ha : 0 < α) (hp : 0 < p) (hy : y ∈ Icc 0 1) :
    HasStrictDerivAt (travel α p) (-density α p y) y := by
  apply intervalIntegral.integral_hasStrictDerivAt_left
  · apply ContinuousOn.intervalIntegrable_of_Icc hy.2
    exact fun w hw => (density_contAt ha hp (hy.1.trans hw.1)).continuousWithinAt
  · apply StronglyMeasurable.stronglyMeasurableAtFilter
    apply Measurable.stronglyMeasurable
    unfold density
    fun_prop
  · exact density_contAt ha hp hy.1

private theorem travel_contOn {α p : ℝ} (ha : 0 < α) (hp : 0 < p) :
    ContinuousOn (travel α p) (Icc 0 1) := fun _ hy =>
  (travel_hasStrictDerivAt ha hp hy).hasDerivAt.continuousAt.continuousWithinAt

theorem travel_strictAnti {α p : ℝ} (ha : 0 < α) (hp : 0 < p) :
    StrictAntiOn (travel α p) (Icc 0 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc ..) (travel_contOn ha hp)
  intro y hy
  have hm := interior_subset hy
  rw [(travel_hasStrictDerivAt ha hp hm).hasDerivAt.deriv]
  exact neg_neg_of_pos (inv_pos.mpr (speed_pos ha hp hm.1))

/-- At any lower endpoint strictly below one, travel time strictly decreases with p. -/
theorem travel_strictAnti_param {α y : ℝ} (ha : 0 < α) (hy : y ∈ Ico 0 1) :
    StrictAntiOn (fun p => travel α p y) (Ioi 0) := by
  intro p hp q hq hpq
  have hc {s : ℝ} (hs : 0 < s) : ContinuousOn (density α s) (Icc y 1) :=
    fun _ hw => (density_contAt ha hs (hy.1.trans hw.1)).continuousWithinAt
  have hlt {w : ℝ} (hw : 0 ≤ w) : density α q w < density α p w := by
    apply inv_lt_inv₀ (speed_pos ha hq hw) (speed_pos ha hp hw) |>.2
    gcongr
  apply intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hy.2 (hc hq) (hc hp)
  · exact fun w hw => (hlt (hy.1.trans hw.1.le)).le
  · exact ⟨y, left_mem_Icc.mpr hy.2.le, hlt hy.1⟩

theorem travel_zero_strictAnti {α : ℝ} (ha : 0 < α) :
    StrictAntiOn (fun p => travel α p 0) (Ioi 0) := travel_strictAnti_param ha ⟨le_rfl, zero_lt_one⟩

@[simp] theorem branch_travel_one (α p : ℝ) : travel α p 1 = 0 := by simp [travel]

theorem recip_spec {α p y t : ℝ} (ha : 0 < α) (hp : 0 < p) (hy : y ∈ Icc 0 1)
    (he : travel α p y = t) : recipAt α p t = y := by
  subst t
  exact (travel_strictAnti ha hp).injOn.leftInvOn_invFunOn hy

theorem ratio_of_travel {α p y L : ℝ} (ha : 0 < α) (hp : 0 < p) (hy : y ∈ Icc 0 1)
    (he : travel α p y = L/2) : ratio α p L = y⁻¹ := by rw [ratio, recip_spec ha hp hy he]

/-- Two-sided inverse laws hold up to and including the finite terminal time. -/
theorem recipAt_closed_spec {α p t : ℝ} (ha : 0 < α) (hp : 0 < p)
    (ht : t ∈ Icc 0 (travel α p 0)) :
    recipAt α p t ∈ Icc 0 1 ∧ travel α p (recipAt α p t) = t := by
  obtain ⟨y, hy, hyt⟩ := intermediate_value_Icc' zero_le_one (travel_contOn ha hp)
    (show t ∈ Icc (travel α p 1) (travel α p 0) by simpa using ht)
  rw [recip_spec ha hp hy hyt]
  exact ⟨hy, hyt⟩

theorem recipAt_before {α p t : ℝ} (ha : 0 < α) (hp : 0 < p)
    (ht : t ∈ Ico 0 (travel α p 0)) :
    recipAt α p t ∈ Ioc 0 1 ∧ travel α p (recipAt α p t) = t := by
  obtain ⟨hy, he⟩ := recipAt_closed_spec ha hp ⟨ht.1, ht.2.le⟩
  refine ⟨⟨lt_of_le_of_ne hy.1 ?_, hy.2⟩, he⟩
  intro h
  rw [← h] at he
  exact ht.2.ne he.symm

@[simp] theorem branch_recip_zero {α p : ℝ} (ha : 0 < α) (hp : 0 < p) : recipAt α p 0 = 1 :=
  recip_spec ha hp ⟨zero_le_one, le_rfl⟩ (branch_travel_one α p)

/-- At positive common times, increasing the parameter strictly lowers the reciprocal. -/
theorem recipAt_lt_of_param_lt {α p q t : ℝ} (ha : 0 < α) (hp : 0 < p) (hpq : p < q)
    (ht : 0 < t) (bp : t < travel α p 0) (bq : t < travel α q 0) :
    recipAt α q t < recipAt α p t := by
  obtain ⟨yp, ep⟩ := recipAt_closed_spec ha hp ⟨ht.le, bp.le⟩
  obtain ⟨yq, eq⟩ := recipAt_closed_spec ha (hp.trans hpq) ⟨ht.le, bq.le⟩
  have hs : recipAt α p t < 1 := by
    refine lt_of_le_of_ne yp.2 fun h => ht.ne' ?_
    simpa [h] using ep.symm
  have h := travel_strictAnti_param ha ⟨yp.1, hs⟩ hp (hp.trans hpq) hpq
  change travel α q (recipAt α p t) < travel α p (recipAt α p t) at h
  have h' : travel α q (recipAt α p t) < travel α q (recipAt α q t) := h.trans_eq (ep.trans eq.symm)
  exact lt_of_not_ge fun hn => h'.not_ge ((travel_strictAnti ha (hp.trans hpq)).antitoneOn yp yq hn)

/-- The first-branch physical matching residual is strictly ordered even if r=0 or r=c. -/
theorem branch_residual_lt {α r c p q : ℝ} (ha : 0 < α) (hr : 0 ≤ r) (hc : 0 < c)
    (hp : 0 < p) (hpq : p < q) (bp : max r c/2 < travel α p 0)
    (bq : max r c/2 < travel α q 0) :
    ratio α p r - (ratio α p c)⁻¹ < ratio α q r - (ratio α q c)⁻¹ := by
  have br := div_le_div_of_nonneg_right (le_max_left r c) (by norm_num : (0:ℝ) ≤ 2)
  have bc := div_le_div_of_nonneg_right (le_max_right r c) (by norm_num : (0:ℝ) ≤ 2)
  have hc' := recipAt_lt_of_param_lt ha hp hpq (half_pos hc) (bc.trans_lt bp) (bc.trans_lt bq)
  have hr' : ratio α p r ≤ ratio α q r := by
    rcases hr.eq_or_lt with h | h
    · simp [← h, ratio, branch_recip_zero ha hp, branch_recip_zero ha (hp.trans hpq)]
    · apply le_of_lt
      have ht := half_pos h
      exact (inv_lt_inv₀ (recipAt_before ha hp ⟨ht.le, br.trans_lt bp⟩).1.1
        (recipAt_before ha (hp.trans hpq) ⟨ht.le, br.trans_lt bq⟩).1.1).2
          (recipAt_lt_of_param_lt ha hp hpq ht (br.trans_lt bp) (br.trans_lt bq))
  simp only [ratio, inv_inv] at hr' ⊢
  linarith

theorem branch_unique {α r c E p q : ℝ} (ha : 0 < α) (hr : 0 ≤ r) (hc : 0 < c)
    (hp : 0 < p) (hq : 0 < q) (bp : max r c/2 < travel α p 0) (bq : max r c/2 < travel α q 0)
    (ep : ratio α p r - (ratio α p c)⁻¹ = E) (eq : ratio α q r - (ratio α q c)⁻¹ = E) : p=q := by
  rcases lt_trichotomy p q with h | h | h
  · exact False.elim ((branch_residual_lt ha hr hc hp h bp bq).ne (ep.trans eq.symm))
  · exact h
  · exact False.elim ((branch_residual_lt ha hr hc hq h bq bp).ne (eq.trans ep.symm))

end JFIC
