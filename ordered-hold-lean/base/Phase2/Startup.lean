import Phase2.Lipschitz

open Set MeasureTheory Filter
noncomputable section
namespace JFI180

private theorem start_norm_le_euclid (z : State) : ‖z‖ ≤ euclid z := by
  change max |z.1| |z.2| ≤ Real.sqrt (z.1^2 + z.2^2)
  have hp : 0 ≤ z.1^2 + z.2^2 := by positivity
  have h := Real.sq_sqrt hp
  have hn := Real.sqrt_nonneg (z.1^2 + z.2^2)
  apply max_le <;> rw [abs_le] <;> constructor <;> nlinarith [sq_nonneg z.1, sq_nonneg z.2]

/-- Uniform transient estimate, with no restriction on the number of deliveries. -/
theorem startup_bound : ∃ K : ℝ, 0 ≤ K ∧ ∀ (S : Timing) (x0 u : State) (x : Path),
    Solution S x0 u x → ∀ t ∈ Icc 0 H, ‖x t‖ ≤ K * max (euclid x0) (euclid u) := by
  refine ⟨12 * Real.exp (24*H), by positivity, ?_⟩
  intro S x0 u x sol
  let J := max (euclid x0) (euclid u)
  have hx0 : ‖x0‖ ≤ J := (start_norm_le_euclid _).trans (le_max_left _ _)
  have hu : ‖u‖ ≤ J := (start_norm_le_euclid _).trans (le_max_right _ _)
  have hH : (0:ℝ) ≤ H := by norm_num [H]
  have hc : ContinuousOn (fun s => ‖x s‖ / Real.exp (24*s)) (Icc 0 H) :=
    (sol.1.mono Icc_subset_Ici_self).norm.div (by fun_prop) (fun _ _ => Real.exp_ne_zero _)
  obtain ⟨p, hp, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hH) hc
  let M := ‖x p‖ / Real.exp (24*p)
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hist (s : ℝ) (hs : s ∈ Icc 0 H) : ‖x s‖ ≤ Real.exp (24*s)*M := by
    rw [mul_comm]; exact (div_le_iff₀ (Real.exp_pos _)).mp (hmax hs)
  have rhsB (s : ℝ) (hs : s ∈ Ioc 0 p) : ‖rhs S u x s‖ ≤ 12*Real.exp (24*s)*M + 5*‖u‖ := by
    have hd := rhs_diff_bound S u x (fun _ => 0) hs.1.le hM (by
      intro v hv
      simpa using hist v ⟨hv.1,hv.2.trans (hs.2.trans hp.2)⟩)
    exact (norm_le_norm_add_norm_sub' _ _).trans ((add_le_add (rhs_zero_bound S u s) hd).trans_eq (add_comm ..))
  have hi : IntervalIntegrable (fun s => 12*Real.exp (24*s)*M) volume 0 p :=
    Continuous.intervalIntegrable (by fun_prop) ..
  have hb := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) hp.1
    (Eventually.of_forall rhsB) (hi.add intervalIntegrable_const)
  rw [intervalIntegral.integral_add hi intervalIntegrable_const] at hb
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hb
  have hq := kernel_bound hp.1 hM
  have hxp : ‖x p‖ ≤ ‖x0‖ + ‖∫ s in 0..p, rhs S u x s‖ := by
    conv_lhs => rw [sol.2 p hp.1]
    exact norm_add_le _ _
  have heq : M * Real.exp (24*p) = ‖x p‖ := div_mul_cancel₀ _ (Real.exp_ne_zero _)
  have he : 1 ≤ Real.exp (24*p) := Real.one_le_exp (by linarith [hp.1])
  have hpu : p * (5*‖u‖) ≤ 1*(5*‖u‖) :=
    mul_le_mul_of_nonneg_right (hp.2.trans (by norm_num [H])) (by positivity)
  have hMJ : M ≤ 12*J := by nlinarith [mul_le_mul_of_nonneg_left he hM]
  intro t ht
  calc ‖x t‖ ≤ Real.exp (24*t) * M := hist _ ht
       _ ≤ Real.exp (24*H) * (12*J) := mul_le_mul (Real.exp_le_exp.mpr (by linarith [ht.2])) hMJ hM (Real.exp_pos _).le
       _ = _ := by ring

/-- Truncate the interval to its startup support before estimating by the supremum. -/
private theorem start_scalar_cost {h d' : ℝ} (A : JFI.Schedule h d') (ha : A.a 0 ≤ H)
    (u : State) (x : Path) (f : State → ℝ) (hf : ∀ z, ‖f z‖ ≤ ‖z‖)
    {K J T : ℝ} (hu : ‖u‖ ≤ J) (hT : 0 ≤ T)
    (hx : ∀ t ∈ Icc 0 H, ‖x t‖ ≤ K*J) :
    (∫ t in 0..T, (startup A (f u) (fun v => f (x v)) t)^2) ≤ (wt H * (1+K) * J)^2 := by
  let g := fun t => (startup A (f u) (fun v => f (x v)) t)^2
  let D := min T H
  have hD : 0 ≤ D := le_min hT (by norm_num [H])
  have hDH : D ≤ H := min_le_right ..
  have hDT : D ≤ T := min_le_left ..
  have hw : 0 < wt H := Real.exp_pos _
  have hcut : (∫ t in 0..T, g t) = ∫ t in 0..D, g t := by
    rw [intervalIntegral.integral_of_le hT, intervalIntegral.integral_of_le hD]
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioc (Ioc_subset_Ioc_right hDT)
    intro t ht
    have htD : ¬ t ≤ D := fun h => ht.2 ⟨ht.1.1, h⟩
    have htH : H < t := lt_of_not_ge (fun h => htD (le_min ht.1.2 h))
    simp [g, startup, not_lt.mpr (ha.trans htH.le)]
  change (∫ t in 0..T, g t) ≤ _
  rw [hcut]
  have hb (t : ℝ) (ht : t ∈ uIoc 0 D) : ‖g t‖ ≤ (wt H * (1+K) * J)^2 := by
    rw [uIoc_of_le hD] at ht
    have htH := ht.2.trans hDH
    have hxp := (hf (x t)).trans (hx t ⟨ht.1.le,htH⟩)
    have hwt : wt t ≤ wt H := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left htH (by norm_num [rate]))
    by_cases hta : t < A.a 0
    · have hd := (norm_sub_le (f u) (f (x t))).trans (add_le_add ((hf u).trans hu) hxp)
      have hmul := mul_le_mul hwt hd (norm_nonneg _) hw.le
      have hd' : |wt t*(f u-f (x t))| ≤ wt H*(1+K)*J := by
        rw [abs_mul, abs_of_pos (show 0 < wt t from Real.exp_pos _)]
        rw [show wt H*(1+K)*J = wt H*(J+K*J) by ring]
        exact hmul
      simpa [g, startup, hta, Real.norm_eq_abs, sq_abs] using
        (pow_le_pow_left₀ (abs_nonneg _) hd' 2)
    · simpa [g, startup, hta] using sq_nonneg (wt H*(1+K)*J)
  have hh := intervalIntegral.norm_integral_le_of_norm_le_const hb
  rw [sub_zero, abs_of_nonneg hD] at hh
  exact (le_abs_self _).trans (hh.trans (mul_le_of_le_one_right (sq_nonneg _) (hDH.trans (by norm_num [H]))))

theorem startup_cost : ∃ B : ℝ, 0 < B ∧ ∀ (S : Timing), S.Legal → ∀ (x0 u : State) (x : Path),
    Solution S x0 u x → ∀ T : ℝ, 0 ≤ T →
    18*(∫ t in 0..T, (startup S.one u.1 (fun v => (x v).1) t)^2) +
    72*(∫ t in 0..T, (startup S.two u.2 (fun v => (x v).2) t)^2) ≤ B*(max (euclid x0) (euclid u))^2 := by
  obtain ⟨K,hK,hb⟩ := startup_bound
  have hw : 0 < wt H := Real.exp_pos _
  refine ⟨90*(wt H*(1+K))^2, by positivity, ?_⟩
  intro S hlegal x0 u x sol T hT
  obtain ⟨⟨_,_,h1⟩,⟨_,_,h2⟩⟩ := hlegal
  have hu := (start_norm_le_euclid u).trans (le_max_right (euclid x0) _)
  have hfirst := start_scalar_cost S.one h1.2.2.2 u x Prod.fst norm_fst_le hu hT (hb S x0 u x sol)
  have hsecond := start_scalar_cost S.two h2.2.2.2 u x Prod.snd norm_snd_le hu hT (hb S x0 u x sol)
  linarith only [hfirst, hsecond]

end JFI180
