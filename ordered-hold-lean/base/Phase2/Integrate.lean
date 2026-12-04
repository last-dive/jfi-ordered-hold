import Phase2.Balance
import Phase2.Certificate
import Phase2.Error
import Phase2.Gains
import Phase2.HardGain
import Phase2.StorageFlow

open Set MeasureTheory
noncomputable section
namespace JFI180

/-- On a finite horizon the squared weighted link output is paid for by its
weighted input. Only the startup part of the physical error is left over. -/
private theorem link_budget {h δ g G T : ℝ} (sched : JFI.Schedule h δ)
    (hg : JFI.IsGain sched g) (hinflate : Real.exp (rate*(h+δ))*g ≤ G)
    (hT : 0 ≤ T) (f v s : ℝ → ℝ) (hf : Loc2 f)
    (hy : IntervalIntegrable (fun t => (wt t * f t)^2) volume 0 T)
    (hv : IntervalIntegrable (fun t => v t^2) volume 0 T)
    (hs : IntervalIntegrable (fun t => s t^2) volume 0 T)
    (he : ∀ t ∈ Icc 0 T, v t^2 = (wt t * sched.output f t)^2 + s t^2) :
    -(∫ t in 0..T, s t^2) ≤ ∫ t in 0..T, G^2*(wt t*f t)^2 - v t^2 := by
  apply Balance.channel_budget hT _ _ _ _ hy hv hs he
  refine (hard_weighted sched hg f hf T hT).trans (mul_le_mul_of_nonneg_right ?_ ?_)
  · exact pow_le_pow_left₀ (mul_nonneg (Real.exp_pos _).le hg.1) hinflate 2
  · exact intervalIntegral.integral_nonneg hT fun _ _ => sq_nonneg _

/-- Weighted storage along the actual solution is bounded by its initial value
and the two startup energies, uniformly over finite nonnegative horizons. -/
theorem energy_before_startcost (S : Timing) (x0 u : State) (x : Path)
    (sol : Solution S x0 u x) {T : ℝ} (hT : 0 ≤ T) :
    storage (xw x T) ≤ storage x0 +
      18*(∫ t in 0..T, (startup S.one u.1 (fun v => (x v).1) t)^2) +
      72*(∫ t in 0..T, (startup S.two u.2 (fun v => (x v).2) t)^2) := by
  let X := xw x
  let Y := yw S u x
  let V := vw S u x
  let D := fun t => dstore (X t) (rate • X t + Y t)
  let Q₁ := fun t => g1^2*(Y t).1^2 - (V t).1^2
  let Q₂ := fun t => g2^2*(Y t).2^2 - (V t).2^2
  have hy := yw_loc2 S u x sol.1
  have hv := vw_loc2 S u x sol.1
  have hf := rhs_loc2 S u x sol.1
  have hy₁ := Balance.sq_integrable hy.1 hT
  have hy₂ := Balance.sq_integrable hy.2 hT
  have hv₁ := Balance.sq_integrable hv.1 hT
  have hv₂ := Balance.sq_integrable hv.2 hT
  have hc : ContinuousOn x (Icc 0 T) := sol.1.mono Icc_subset_Ici_self
  have h₁ := link_budget S.one (gain_one S.one) inflate_one hT _ _ _ hf.1 hy₁ hv₁
    (Balance.startup_sq_integrable S.one u.1 _ hT hc.fst) (fun _ ht => error_one sol ht.1)
  have h₂ := link_budget S.two (gain_two S.two) inflate_two hT _ _ _ hf.2 hy₂ hv₂
    (Balance.startup_sq_integrable S.two u.2 _ hT hc.snd) (fun _ ht => error_two sol ht.1)
  have hp (t : ℝ) (_ : t ∈ Icc 0 T) : D t + 18*Q₁ t + 72*Q₂ t ≤ 0 := by
    simpa only [D, Q₁, Q₂, X, Y, V, Balance.closedY_eq_yw] using cert_diss (X t) (V t)
  have hbalance := Balance.two_channel hT D Q₁ Q₂
    (Balance.deriv_integrable hT (xw_loc2 x sol.1) hy)
    ((hy₁.const_mul _).sub hv₁) ((hy₂.const_mul _).sub hv₂) hp h₁ h₂
  have hflow : storage (xw x T) - storage x0 = ∫ t in 0..T, D t :=
    storage_evolution S x0 u x sol hT
  linarith only [hflow, hbalance]

end JFI180
