import WeightedAB.Model

open Set MeasureTheory Filter
open scoped ENNReal Topology
noncomputable section
namespace JFIWeighted

/-- The cell's first moment is controlled by its unweighted second moment. -/
private theorem integral_le_sqrt_mul_cellNorm {h : ℝ} (hh : 0 < h) {f : ℝ → ℝ}
    (hc : ContinuousOn f (Icc 0 h)) :
    (∫ t in 0..h, f t) ≤ Real.sqrt h * cellNorm h f := by
  let m := (∫ t in 0..h, f t) / h
  have hm : m * h = ∫ t in 0..h, f t := div_mul_cancel₀ _ hh.ne'
  have hc' : ContinuousOn f (uIcc 0 h) := by rwa [uIcc_of_le hh.le]
  have h₂ : IntervalIntegrable (fun t => f t ^ 2) volume 0 h :=
    (hc'.pow 2).intervalIntegrable
  have h₁ := (hc'.intervalIntegrable (μ := volume)).const_mul (2*m)
  have hv : 0 ≤ ∫ t in 0..h, (f t ^ 2 - (2*m) * f t) + m ^ 2 := by
    apply intervalIntegral.integral_nonneg hh.le
    intro t _
    nlinarith only [sq_nonneg (f t - m)]
  rw [intervalIntegral.integral_add (h₂.sub h₁) intervalIntegrable_const,
    intervalIntegral.integral_sub h₂ h₁, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul, ← hm] at hv
  rw [cellNorm, ← Real.sqrt_mul hh.le, ← hm]
  exact Real.le_sqrt_of_sq_le (by nlinarith only [mul_nonneg hh.le hv])

/-- Uniform-in-template pointwise bound for the weighted reflected cell. The integer `n`
counts enough whole periods to cover every cell length `d+x`; the whole-period identity
is `JFI.prim_nat_add` from the phase-I periodic construction. -/
theorem smoothing {h d α : ℝ} (hh : 0 < h) (hd : 0 ≤ d) (ha : 0 ≤ α) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : ℝ → ℝ), Good h f → ∀ x ∈ Icc 0 h,
      cell h d α f x ≤ C * cellNorm h f := by
  obtain ⟨n, hn⟩ := exists_nat_gt ((d+h)/h)
  have hlen := (div_lt_iff₀ hh).mp hn
  let E := Real.exp (α * (d+h))
  have hE : 0 ≤ E := (Real.exp_pos _).le
  refine ⟨E * n * Real.sqrt h, by positivity, ?_⟩
  intro f hf x hx
  let L := d+x
  have hL : 0 ≤ L := add_nonneg hd hx.1
  have hL' : L ≤ d+h := add_le_add_right hx.2 d
  have integ := JFI.per_intervalIntegrable hh hf.cont
  have hper (t : ℝ) : 0 ≤ JFI.per h f t := by
    have ht := JFI.phase_mem hh t
    exact hf.nn _ ⟨sub_nonneg.mpr ht.2.le, sub_le_self _ ht.1⟩
  have hw : Continuous (fun t : ℝ => Real.exp (α * (L-t))) := by fun_prop
  have hweighted : cell h d α f x ≤ E * JFI.prim h f L := by
    unfold cell wprim JFI.prim
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hL ((integ 0 L).continuousOn_mul hw.continuousOn)
      ((integ 0 L).const_mul E) ?_
    intro t ht
    exact mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ((sub_le_self L ht.1).trans hL') ha)) (hper t)
  have hunweighted : JFI.prim h f L ≤ (n : ℝ) * ∫ t in 0..h, f t := calc
    JFI.prim h f L ≤ JFI.prim h f ((n : ℝ)*h) :=
      intervalIntegral.integral_mono_interval le_rfl hL (hL'.trans hlen.le)
        (Eventually.of_forall hper) (integ _ _)
    _ = _ := by
      simpa using JFI.prim_nat_add hh hf.cont n (x := 0) ⟨le_rfl, hh.le⟩
  calc
    cell h d α f x ≤ E * JFI.prim h f L := hweighted
    _ ≤ E * ((n : ℝ) * ∫ t in 0..h, f t) := mul_le_mul_of_nonneg_left hunweighted hE
    _ ≤ E * ((n : ℝ) * (Real.sqrt h * cellNorm h f)) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (integral_le_sqrt_mul_cellNorm hh hf.cont) n.cast_nonneg) hE
    _ = _ := by ring

end JFIWeighted
