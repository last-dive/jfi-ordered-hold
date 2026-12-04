import Phase2.Model

open Set MeasureTheory
noncomputable section
namespace JFI180
namespace Balance

theorem closedY_eq_yw (S : Timing) (u : State) (x : Path) (t : ℝ) :
    closedY (xw x t) (vw S u x t) = yw S u x t := by
  ext <;> simp [closedY, xw, vw, yw, rhs, plant] <;> ring

/-- The storage derivative is a sum of products of locally square-integrable signals. -/
theorem deriv_integrable {X Y : Path} {T : ℝ} (hT : 0 ≤ T)
    (hx : Loc2 (fun t => (X t).1) ∧ Loc2 (fun t => (X t).2))
    (hy : Loc2 (fun t => (Y t).1) ∧ Loc2 (fun t => (Y t).2)) :
    IntervalIntegrable (fun t => dstore (X t) (rate • X t + Y t)) volume 0 T := by
  apply (intervalIntegrable_iff_integrableOn_Icc_of_le hT).2
  have x₁ := hx.1 T hT
  have x₂ := hx.2 T hT
  have y₁ := hy.1 T hT
  have y₂ := hy.2 T hT
  exact (((x₁.const_mul 60).add (x₂.const_mul 6)).integrable_mul
    ((x₁.const_mul rate).add y₁)).add
    (((x₁.const_mul 6).add (x₂.const_mul 8)).integrable_mul ((x₂.const_mul rate).add y₂))

theorem sq_integrable {f : ℝ → ℝ} (hf : Loc2 f) {T : ℝ} (hT : 0 ≤ T) :
    IntervalIntegrable (fun t => f t ^ 2) volume 0 T :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le hT).2 (hf T hT).integrable_sq

theorem startup_sq_integrable {h δ : ℝ} (S : JFI.Schedule h δ) (u : ℝ) (f : ℝ → ℝ)
    {T : ℝ} (hT : 0 ≤ T) (hf : ContinuousOn f (Icc 0 T)) :
    IntervalIntegrable (fun t => (startup S u f t)^2) volume 0 T := by
  apply (intervalIntegrable_iff_integrableOn_Icc_of_le hT).2
  have hc : ContinuousOn (fun t => (wt t * (u - f t))^2) (Icc 0 T) := by
    unfold wt
    fun_prop
  convert! hc.integrableOn_Icc.indicator (μ := volume) (measurableSet_Iio (a := S.a 0)) using 1
  ext t
  by_cases ht : t < S.a 0 <;> simp [startup, Set.indicator, ht]

/-- Recover the cost for a channel from its hard gain and its disjoint startup term.
Integrate the *difference* of the two known integrable squares: this avoids needing
any independent integrability hypothesis on the schedule operator's output. -/
theorem channel_budget {T G : ℝ} (hT : 0 ≤ T) (y v o s : ℝ → ℝ)
    (hy : IntervalIntegrable (fun t => y t ^ 2) volume 0 T)
    (hv : IntervalIntegrable (fun t => v t ^ 2) volume 0 T)
    (hs : IntervalIntegrable (fun t => s t ^ 2) volume 0 T)
    (he : ∀ t ∈ Icc 0 T, v t ^ 2 = o t ^ 2 + s t ^ 2)
    (hg : (∫ t in 0..T, o t ^ 2) ≤ G^2 * ∫ t in 0..T, y t ^ 2) :
    -(∫ t in 0..T, s t ^ 2) ≤ ∫ t in 0..T, G^2 * y t ^ 2 - v t ^ 2 := by
  have hdiff : (∫ t in 0..T, v t^2 - s t^2) = ∫ t in 0..T, o t^2 := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hT]
    intro t ht
    exact sub_eq_of_eq_add (he t ht)
  rw [intervalIntegral.integral_sub hv hs] at hdiff
  rw [intervalIntegral.integral_sub (hy.const_mul _) hv, intervalIntegral.integral_const_mul]
  linarith

/-- Integrate the certificate before using the two independent channel budgets. -/
theorem two_channel {T : ℝ} (hT : 0 ≤ T) (D Q₁ Q₂ : ℝ → ℝ)
    (hD : IntervalIntegrable D volume 0 T)
    (h₁ : IntervalIntegrable Q₁ volume 0 T) (h₂ : IntervalIntegrable Q₂ volume 0 T)
    (hp : ∀ t ∈ Icc 0 T, D t + 18*Q₁ t + 72*Q₂ t ≤ 0)
    {a b : ℝ} (ha : -a ≤ ∫ t in 0..T, Q₁ t) (hb : -b ≤ ∫ t in 0..T, Q₂ t) :
    (∫ t in 0..T, D t) ≤ 18*a + 72*b := by
  have hh := intervalIntegral.integral_mono_on hT
    ((hD.add (h₁.const_mul 18)).add (h₂.const_mul 72)) (intervalIntegrable_const (c := (0:ℝ))) hp
  rw [intervalIntegral.integral_add (hD.add (h₁.const_mul 18)) (h₂.const_mul 72),
    intervalIntegral.integral_add hD (h₁.const_mul 18)] at hh
  simp only [intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_zero] at hh
  linarith

end Balance
end JFI180
