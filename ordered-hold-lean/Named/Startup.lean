import Named.StartupBound

open Set MeasureTheory Matrix
noncomputable section
namespace JFID.CL
variable {m : ℕ} {n : Fin m → ℕ}

private def weightSum (R : Weights n) := ∑ i, ∑ j, ∑ k, |R i j k|

private theorem bquad_le_abs (R : Weights n) (v : Vec n) {A : ℝ}
    (hA : ∀ j, |v j| ≤ A) : |bquad R v| ≤ weightSum R * A^2 := by
  unfold bquad quad dotProduct Matrix.mulVec weightSum
  simp only [dotProduct, Finset.mul_sum, Finset.sum_mul]
  apply (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  apply (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  apply (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [abs_mul, abs_mul]
  calc |v ⟨i,j⟩| * (|R i j k| * |v ⟨i,k⟩|) = |R i j k| * (|v ⟨i,j⟩| * |v ⟨i,k⟩|) := by ring
       _ ≤ |R i j k| * A^2 := by
         rw [sq]
         exact mul_le_mul_of_nonneg_left (mul_le_mul (hA _) (hA _) (abs_nonneg _) ((abs_nonneg _).trans (hA ⟨i,j⟩))) (abs_nonneg _)

/-- Uniform initial-offset energy bound. No positivity of the block weights or dimension
    assumptions are needed, nor any stability hypothesis on the dynamics. -/
theorem start_cost (B : Budget m) (n : Fin m → ℕ) (C D : Mat n) (R : Weights n)
    (α : ℝ) (ha : 0 ≤ α) : ∃ K : ℝ, 0 ≤ K ∧ ∀ S : Sched B, Legal B S →
      ∀ (x0 u : Vec n) (x : ℝ → Vec n), Sol C D S x0 u x → ∀ T : ℝ, 0 ≤ T →
      (∫ t in 0..T, bquad R (startVec α S u x t)) ≤ K*(max (euc x0) (euc u))^2 := by
  let H := max 0 B.H
  have hH : 0 ≤ H := le_max_left ..
  obtain ⟨L, hL, hsup⟩ := startup_sup_bound B C D H hH
  let c := Real.exp (α*H) * (1+L)
  have hW : 0 ≤ weightSum R := by unfold weightSum; positivity
  refine ⟨weightSum R * c^2 * H, by positivity, ?_⟩
  intro S hlegal x0 u x sol T hT
  let J := max (euc x0) (euc u)
  have hu : ∀ j, |u j| ≤ J := by
    intro j
    apply le_trans _ (le_max_right ..)
    apply Real.le_sqrt_of_sq_le
    rw [sq_abs]
    exact Finset.single_le_sum (fun k _ => sq_nonneg (u k)) (Finset.mem_univ j)
  let g (t : ℝ) := bquad R (startVec α S u x t)
  let b := min T H
  have hb : 0 ≤ b := le_min hT hH
  have hcut : (∫ t in 0..T, g t) = ∫ t in 0..b, g t := by
    rw [intervalIntegral.integral_of_le hT, intervalIntegral.integral_of_le hb]
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioc (Ioc_subset_Ioc_right (min_le_left ..))
    intro t ht
    have hHb : H < t := lt_of_not_ge (fun h => ht.2 ⟨ht.1.1, le_min ht.1.2 h⟩)
    have hzero : startVec α S u x t = 0 := by
      funext j
      have hh := ((hlegal j.1).2.2.2.trans (le_max_right 0 B.H)).trans hHb.le
      simp [startVec, not_lt.mpr hh]
    simp [g, hzero, bquad, quad, dotProduct]
  have hg (t : ℝ) (ht : t ∈ uIoc 0 b) : ‖g t‖ ≤ weightSum R * (c*J)^2 := by
    rw [uIoc_of_le hb] at ht
    have htH := ht.2.trans (min_le_right T H)
    apply bquad_le_abs
    intro j
    by_cases h : t < (S j.1).a 0
    · simp only [startVec, if_pos h, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hx : |x t j| ≤ L*J := (norm_le_pi_norm (x t) j).trans (hsup S x0 u x sol t ⟨ht.1.le, htH⟩)
      calc Real.exp (α*t) * |u j-x t j| ≤ Real.exp (α*H) * (J+L*J) :=
             mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left htH ha))
               ((abs_sub ..).trans (add_le_add (hu j) hx)) (abs_nonneg _) (Real.exp_pos _).le
           _ = c*J := by dsimp [c]; ring
    · simp only [startVec, if_neg h, abs_zero]
      have hJ := (abs_nonneg _).trans (hu j)
      dsimp [c]; positivity
  have h := intervalIntegral.norm_integral_le_of_norm_le_const hg
  rw [sub_zero, abs_of_nonneg hb] at h
  change (∫ t in 0..T, g t) ≤ _
  rw [hcut]
  calc (∫ t in 0..b, g t) ≤ ‖∫ t in 0..b, g t‖ := le_abs_self _
       _ ≤ _ := h
       _ ≤ weightSum R * (c*J)^2 * H := mul_le_mul_of_nonneg_left (min_le_right ..) (by positivity)
       _ = _ := by change _ = weightSum R * c^2 * H * J^2; ring

end JFID.CL
