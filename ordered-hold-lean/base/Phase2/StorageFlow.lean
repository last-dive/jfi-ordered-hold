import Phase2.Regular
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

open Set MeasureTheory Filter
noncomputable section
namespace JFI180

/-- Project the physical integral equation before applying the scalar absolute-continuity
FTC. The representative `z` need only agree with the physical path for nonnegative time. -/
private theorem projected_flow (S : Timing) (x0 u : State) (x : Path) (sol : Solution S x0 u x)
    (hI : ∀ t, 0 ≤ t → IntervalIntegrable (rhs S u x) volume 0 t)
    (L : State →L[ℝ] ℝ) {T : ℝ} (hT : 0 ≤ T) :
    ∃ z : ℝ → ℝ, (∀ t, 0 ≤ t → z t = L (xw x t)) ∧ AbsolutelyContinuousOnInterval z 0 T ∧
      ∀ᵐ t, t ∈ uIcc 0 T → HasDerivAt z (L (rate • xw x t + yw S u x t)) t := by
  let f := fun t => L (rhs S u x t)
  let p := fun t => L x0 + ∫ v in 0..t, f v
  have hp (t : ℝ) (ht : 0 ≤ t) : p t = L (x t) := by
    dsimp [p, f]
    rw [L.intervalIntegral_comp_comm (hI t ht), sol.2 t ht, map_add]
  have hf : IntervalIntegrable f volume 0 T :=
    ⟨L.integrable_comp (hI T hT).1, L.integrable_comp (hI T hT).2⟩
  have hw : ContDiff ℝ 1 wt := by unfold wt; fun_prop
  have hc : ContDiff ℝ 1 (fun _ : ℝ => L x0) := contDiff_const
  have hac : AbsolutelyContinuousOnInterval p 0 T :=
    hc.contDiffOn.absolutelyContinuousOnInterval.fun_add
      (hf.absolutelyContinuousOnInterval_intervalIntegral (c := 0) (by simp))
  refine ⟨fun t => wt t * p t, ?_, hw.contDiffOn.absolutelyContinuousOnInterval.fun_mul hac, ?_⟩
  · intro t ht
    simp [hp t ht, xw]
  · filter_upwards [hf.ae_hasDerivAt_integral] with t ht
    intro hm
    have h0 : 0 ≤ t := ((uIcc_of_le hT) ▸ hm : t ∈ Icc 0 T).1
    have dw : HasDerivAt wt (wt t * rate) t := by
      change HasDerivAt (fun v => Real.exp (rate * v)) (Real.exp (rate * t) * rate) t
      simpa using ((hasDerivAt_id t).const_mul rate).exp
    have dp : HasDerivAt p (f t) t := (ht hm 0 (by simp)).const_add _
    apply (dw.mul dp).congr_deriv
    simp [hp t h0, xw, yw, f, smul_eq_mul]
    ring

/-- Exact storage balance on a finite horizon. The product rule is applied a.e., so
no derivative at a sampling or holding switch is required. -/
theorem storage_evolution (S : Timing) (x0 u : State) (x : Path) (sol : Solution S x0 u x)
    {T : ℝ} (hT : 0 ≤ T) : storage (xw x T) - storage x0 =
    ∫ t in 0..T, dstore (xw x t) (rate • xw x t + yw S u x t) := by
  have hI (t : ℝ) (ht : 0 ≤ t) : IntervalIntegrable (rhs S u x) volume 0 t :=
    rhs_integrable_on S u x ht (sol.1.mono Icc_subset_Ici_self)
  obtain ⟨p, hp, ap, dp⟩ := projected_flow S x0 u x sol hI (ContinuousLinearMap.fst ℝ ℝ ℝ) hT
  obtain ⟨q, hq, aq, dq⟩ := projected_flow S x0 u x sol hI (ContinuousLinearMap.snd ℝ ℝ ℝ) hT
  let V := fun t => storage (p t, q t)
  have ac : AbsolutelyContinuousOnInterval V 0 T := by
    dsimp [V, storage]; simp only [pow_two]
    exact (((ap.fun_mul ap).const_mul 30).fun_add ((ap.const_mul 6).fun_mul aq)).fun_add
      ((aq.fun_mul aq).const_mul 4)
  have eV (t : ℝ) (ht : 0 ≤ t) : V t = storage (xw x t) := by simp [V, hp t ht, hq t ht]
  have e0 : xw x 0 = x0 := by simp [xw, wt, sol.2 0 le_rfl]
  rw [← e0, ← eV T hT, ← eV 0 le_rfl, ← ac.integral_deriv_eq_sub]
  apply intervalIntegral.integral_congr_ae
  filter_upwards [dp, dq] with t dp dq
  intro ht
  have hm := uIoc_subset_uIcc ht
  have h0 : 0 ≤ t := ((uIcc_of_le hT) ▸ hm : t ∈ Icc 0 T).1
  specialize dp hm
  specialize dq hm
  apply HasDerivAt.deriv
  apply ((((dp.pow 2).const_mul 30).add ((dp.const_mul 6).mul dq)).add
    ((dq.pow 2).const_mul 4)).congr_deriv
  simp [dstore, hp t h0, hq t h0]
  ring

end JFI180
