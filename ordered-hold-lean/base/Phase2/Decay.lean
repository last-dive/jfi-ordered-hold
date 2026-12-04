import Phase2.Certificate

open Set MeasureTheory
noncomputable section
namespace JFI180

private theorem euclid_sq (x : State) : (euclid x)^2 = x.1^2+x.2^2 :=
  Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))

private theorem euclid_smul_wt (t : ℝ) (x : State) : euclid (wt t • x) = wt t * euclid x := by
  have hw : 0 < wt t := Real.exp_pos _
  have lhs : 0 ≤ euclid (wt t • x) := Real.sqrt_nonneg _
  have rhs : 0 ≤ wt t * euclid x := mul_nonneg hw.le (Real.sqrt_nonneg _)
  apply (sq_eq_sq₀ lhs rhs).mp
  rw [euclid_sq, mul_pow, euclid_sq]
  change (wt t*x.1)^2+(wt t*x.2)^2=(wt t)^2*(x.1^2+x.2^2)
  ring

/-- From a startup cost controlled by the size of both initial data, recover
    a pointwise Euclidean state bound, without any global-L² trajectory hypothesis. -/
theorem decay_of_storage {B : ℝ} (hB : 0 ≤ B) (x0 u : State) (x : Path) (t : ℝ)
    (hstore : storage (xw x t) ≤ storage x0 + B * (max (euclid x0) (euclid u))^2) :
    euclid (x t) ≤ Real.sqrt (40+B)*Real.exp (-(rate*t))*max (euclid x0) (euclid u) := by
  let J := max (euclid x0) (euclid u)
  have j0 : 0 ≤ J := (Real.sqrt_nonneg _ : 0 ≤ euclid x0).trans (le_max_left _ _)
  have hinit : (euclid x0)^2 ≤ J^2 := (sq_le_sq₀ (Real.sqrt_nonneg _) j0).mpr (le_max_left _ _)
  have hi := storage_upper x0
  rw [← euclid_sq] at hi
  have he : (euclid (xw x t))^2 ≤ (40+B)*J^2 := by
    calc
      _ ≤ storage (xw x t) := by rw [euclid_sq]; exact storage_lower _
      _ ≤ storage x0 + B*J^2 := hstore
      _ ≤ (40+B)*J^2 := by nlinarith
  have hs : 0 ≤ 40+B := by linarith
  have hnorm : euclid (xw x t) ≤ Real.sqrt (40+B)*J := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) j0)).mp
    rwa [mul_pow,Real.sq_sqrt hs]
  rw [xw,euclid_smul_wt] at hnorm
  have h := mul_le_mul_of_nonneg_left hnorm (Real.exp_pos (-(rate*t))).le
  unfold wt at h
  rwa [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero,one_mul,
    ← mul_assoc,mul_comm (Real.exp _)] at h

end JFI180
