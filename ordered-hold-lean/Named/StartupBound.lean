import Named.ClosedModel

open Set MeasureTheory Matrix Filter
noncomputable section
namespace JFID.CL
variable {m : ℕ} {n : Fin m → ℕ} {B : Budget m}

private theorem sup_le_euc (v : Vec n) : ‖v‖ ≤ euc v := by
  apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2
  intro j
  apply Real.le_sqrt_of_sq_le
  rw [Real.norm_eq_abs, sq_abs]
  exact Finset.single_le_sum (fun k _ => sq_nonneg (v k)) (Finset.mem_univ j)

private def asOp (A : Mat n) : Vec n →L[ℝ] Vec n :=
  LinearMap.toContinuousLinearMap (Matrix.toLin' A)

private theorem rhs_hist (C D : Mat n) (S : Sched B) (u : Vec n) (x : ℝ → Vec n)
    {t M : ℝ} (ht : 0 ≤ t) (hu : ‖u‖ ≤ M) (hx : ∀ s ∈ Icc 0 t, ‖x s‖ ≤ M) :
    ‖rhs C D S u x t‖ ≤ (‖asOp C‖ + 2 * ‖asOp D‖) * M := by
  have hh : ‖hold S u x t‖ ≤ M := by
    apply (pi_norm_le_iff_of_nonneg ((norm_nonneg u).trans hu)).2
    intro j
    by_cases h : (S j.1).a 0 ≤ t
    · simp only [hold, dif_pos h]
      let A := S j.1
      let k := (A.holding_exists h).exists.choose
      have happ : A.a k ≤ t := (A.holding_exists h).exists.choose_spec.1
      exact (norm_le_pi_norm (x (A.s k)) j).trans (hx _
        ⟨A.s0.trans (A.inc.monotone (Nat.zero_le k)), (A.after k).trans happ⟩)
    · simpa [hold, h] using (norm_le_pi_norm u j).trans hu
  have hxt := hx t ⟨ht, le_rfl⟩
  have hsub := (norm_sub_le (hold S u x t) (x t)).trans (add_le_add hh hxt)
  calc ‖rhs C D S u x t‖ ≤ ‖(asOp C) (x t)‖ + ‖(asOp D) (hold S u x t - x t)‖ := norm_add_le ..
       _ ≤ ‖asOp C‖ * M + ‖asOp D‖ * (M+M) := add_le_add
         (((asOp C).le_opNorm _).trans (mul_le_mul_of_nonneg_left hxt (norm_nonneg _)))
         (((asOp D).le_opNorm _).trans (mul_le_mul_of_nonneg_left hsub (norm_nonneg _)))
       _ = _ := by ring

/-- Simultaneous finite-horizon state bound for all schedules, before stability. -/
theorem startup_sup_bound (B : Budget m) (C D : Mat n) (H : ℝ) (hH : 0 ≤ H) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (S : Sched B) (x0 u : Vec n) (x : ℝ → Vec n), Sol C D S x0 u x →
      ∀ t ∈ Icc 0 H, ‖x t‖ ≤ K * max (euc x0) (euc u) := by
  let a := ‖asOp C‖ + 2 * ‖asOp D‖
  have ha : 0 ≤ a := by dsimp [a]; positivity
  refine ⟨Real.exp (a*H), (Real.exp_pos _).le, ?_⟩
  intro S x0 u x sol
  let J := max (euc x0) (euc u)
  have hx0 : ‖x0‖ ≤ J := (sup_le_euc _).trans (le_max_left ..)
  have hu : ‖u‖ ≤ J := (sup_le_euc _).trans (le_max_right ..)
  have hc : ContinuousOn (fun s => ‖x s‖ / Real.exp (a*s)) (Icc 0 H) :=
    (sol.1.mono Icc_subset_Ici_self).norm.div (by fun_prop) (fun _ _ => Real.exp_ne_zero _)
  obtain ⟨p, hp, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hH) hc
  let M := ‖x p‖ / Real.exp (a*p)
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hist (s : ℝ) (hs : s ∈ Icc 0 H) : ‖x s‖ ≤ M * Real.exp (a*s) :=
    (div_le_iff₀ (Real.exp_pos _)).mp (hmax hs)
  have hMJ : M ≤ J := by
    by_cases h : M ≤ ‖u‖
    · exact h.trans hu
    have rhsB (s : ℝ) (hs : s ∈ Ioc 0 p) : ‖rhs C D S u x s‖ ≤ a*(M*Real.exp (a*s)) := by
      apply rhs_hist C D S u x hs.1.le
      · exact (le_of_not_ge h).trans (le_mul_of_one_le_right hM (Real.one_le_exp (mul_nonneg ha hs.1.le)))
      · intro v hv
        exact (hist v ⟨hv.1, hv.2.trans (hs.2.trans hp.2)⟩).trans (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hv.2 ha)) hM)
    have hi : IntervalIntegrable (fun s => a*(M*Real.exp (a*s))) volume 0 p :=
      Continuous.intervalIntegrable (by fun_prop) ..
    have hb := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) hp.1
      (Eventually.of_forall rhsB) hi
    let F (s : ℝ) := M * Real.exp (a*s)
    have hd (s : ℝ) : HasDerivAt F (a*(M*Real.exp (a*s))) s := by
      rw [show a*(M*Real.exp (a*s)) = M*(Real.exp (a*s)*(a*1)) by ring]
      exact ((((hasDerivAt_id s).const_mul a).exp).const_mul M)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hp.1
      (fun s _ => (hd s).continuousAt.continuousWithinAt) (fun s _ => hd s) hi] at hb
    have hxp : ‖x p‖ ≤ ‖x0‖ + ‖∫ s in 0..p, rhs C D S u x s‖ := by
      conv_lhs => rw [sol.2 p hp.1]
      exact norm_add_le ..
    have hFp : F p = ‖x p‖ := div_mul_cancel₀ _ (Real.exp_ne_zero _)
    have hF0 : F 0 = M := by simp [F]
    rw [hFp, hF0] at hb
    linarith
  intro t ht
  rw [mul_comm]
  exact (hist t ht).trans (mul_le_mul hMJ
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 ha)) (Real.exp_pos _).le ((norm_nonneg u).trans hu))

end JFID.CL
