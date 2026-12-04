import WeightedAB.Model

open Set MeasureTheory Filter
open scoped ENNReal Topology
noncomputable section
namespace JFIWeighted

variable {h d α : ℝ} {f g : ℝ → ℝ}

/-- The reflection used in the phase-I periodic extension stays in the closed cell. -/
theorem per_nonneg (hh : 0 < h) (hf : Good h f) (x : ℝ) : 0 ≤ JFI.per h f x :=
  hf.nn _ ⟨sub_nonneg.mpr (JFI.phase_mem hh x).2.le,
    sub_le_self _ (JFI.phase_mem hh x).1⟩

theorem wprim_intervalIntegrable (hh : 0 < h) (hf : ContinuousOn f (Icc 0 h))
    (L a b : ℝ) : IntervalIntegrable (fun t => Real.exp (α*(L-t)) * JFI.per h f t) volume a b :=
  (JFI.per_intervalIntegrable hh hf a b).continuousOn_mul (by fun_prop)

/-- Separate the moving endpoint from the integrand. Valid for oriented intervals as well. -/
theorem wprim_factor (h α : ℝ) (f : ℝ → ℝ) (L : ℝ) : wprim h α f L =
    Real.exp (α * L) * ∫ t in 0..L, Real.exp (-(α*t)) * JFI.per h f t := by
  unfold wprim
  simp_rw [mul_sub, sub_eq_add_neg, Real.exp_add, mul_assoc]
  exact intervalIntegral.integral_const_mul _ _

private theorem factor_int (hh : 0 < h) (hf : ContinuousOn f (Icc 0 h)) (a b : ℝ) :
    IntervalIntegrable (fun t => Real.exp (-(α*t)) * JFI.per h f t) volume a b :=
  (JFI.per_intervalIntegrable hh hf a b).continuousOn_mul (by fun_prop)

theorem wprim_continuous (hh : 0 < h) (hf : ContinuousOn f (Icc 0 h)) :
    Continuous (wprim h α f) := by
  change Continuous (fun L => wprim h α f L)
  simp_rw [wprim_factor]
  exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
    (intervalIntegral.continuous_primitive (factor_int hh hf) 0)

theorem wprim_nonneg (hh : 0 < h) (hf : Good h f) {L : ℝ} (hL : 0 ≤ L) :
    0 ≤ wprim h α f L :=
  intervalIntegral.integral_nonneg_of_forall hL (fun t =>
    mul_nonneg (Real.exp_pos _).le (per_nonneg hh hf t))

theorem wprim_mono (hh : 0 < h) (ha : 0 ≤ α) (hf : Good h f) :
    MonotoneOn (wprim h α f) (Ici 0) := by
  intro a ha0 b _ hab
  simp only [wprim_factor]
  let F := fun t => Real.exp (-(α*t)) * JFI.per h f t
  have hi := factor_int (α := α) hh hf.cont
  have hn (t : ℝ) : 0 ≤ F t := mul_nonneg (Real.exp_pos _).le (per_nonneg hh hf t)
  have hin {x y : ℝ} (hle : x ≤ y) : 0 ≤ ∫ t in x..y, F t :=
    intervalIntegral.integral_nonneg_of_forall hle hn
  apply mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hab ha)) _ (hin ha0)
    (Real.exp_pos _).le
  change (∫ t in 0..a, F t) ≤ ∫ t in 0..b, F t
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 a) (hi a b)]
  exact le_add_of_nonneg_right (hin hab)

theorem cell_good (hh : 0 < h) (hd : 0 ≤ d) (ha : 0 ≤ α) (hf : Good h f) :
    Good h (cell h d α f) where
  cont := ((wprim_continuous hh hf.cont).comp (continuous_const.add continuous_id)).continuousOn
  mono := fun _ hx _ hy hxy => wprim_mono hh ha hf (add_nonneg hd hx.1) (add_nonneg hd hy.1)
    (add_le_add_right hxy d)
  nn := fun _ hx => wprim_nonneg hh hf (add_nonneg hd hx.1)

theorem cell_add (hh : 0 < h) (hf : ContinuousOn f (Icc 0 h)) (hg : ContinuousOn g (Icc 0 h))
    (t : ℝ) : cell h d α (fun x => f x + g x) t = cell h d α f t + cell h d α g t := by
  unfold cell wprim
  simp only [JFI.per, mul_add]
  exact intervalIntegral.integral_add (wprim_intervalIntegrable hh hf _ _ _)
    (wprim_intervalIntegrable hh hg _ _ _)

theorem cell_smul (c t : ℝ) : cell h d α (fun x => c * f x) t = c * cell h d α f t := by
  unfold cell wprim JFI.per
  simp only [mul_left_comm (Real.exp _) c]
  exact intervalIntegral.integral_const_mul _ _

alias cell_const_mul := cell_smul

end JFIWeighted
