import Named.CellModel
import Mathlib.MeasureTheory.Function.LpOrder
import Mathlib.Analysis.InnerProductSpace.Spectrum

open MeasureTheory Set Filter Module.End
noncomputable section
namespace JFID

private theorem ae_cell (h : ℝ) : ∀ᵐ x ∂μ h, x ∈ Ioo 0 h :=
  ae_restrict_mem measurableSet_Ioo

/-- The profile at the actual gain gives a strictly positive a.e. eigenvector. -/
theorem gain_has_positive_vector {h d α : ℝ} (hh : 0 < h) (hd : 0 ≤ d) (ha : 0 ≤ α)
    {K : CellSpace h →L[ℝ] CellSpace h} (hK : Acts d α K)
    (hc : ∀ f : ℝ → ℝ, ContinuousOn f (Icc 0 h) → ∀ u ∈ Icc 0 h,
      (∫ w, kernel h d α u w * f w ∂μ h) = JFIWeighted.cell h d α f u) :
    ∃ F : CellSpace h, HasEigenvector K.toLinearMap (JFIC.gain hh hd ha) F ∧
      ∀ᵐ x ∂μ h, 0 < F x := by
  obtain ⟨f, hf, fh, he⟩ := JFIC.gain_profile hh hd ha
  have hf₂ : MemLp f 2 (μ h) := by
    apply memLp_of_bounded (a := 0) (b := f h) _
      ((hf.cont.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo)
    filter_upwards [ae_cell h] with x hx
    have hx' := Ioo_subset_Icc_self hx
    exact ⟨hf.nn x hx', hf.mono hx' ⟨hh.le, le_rfl⟩ hx'.2⟩
  let F : CellSpace h := hf₂.toLp f
  have rep : ⇑F =ᵐ[μ h] f := hf₂.coeFn_toLp
  have pos : ∀ᵐ x ∂μ h, 0 < F x := by
    filter_upwards [ae_cell h, rep] with x hx hrep
    rw [hrep]
    have hp := JFIC.wprim_pos (α := α) hh (add_pos_of_nonneg_of_pos hd hx.1) hf (fh.symm ▸ zero_lt_one)
    change 0 < JFIWeighted.cell h d α f x at hp
    rw [he x (Ioo_subset_Icc_self hx)] at hp
    exact pos_of_mul_pos_right hp (JFIC.gain_pos hh hd ha).le
  refine ⟨F, ⟨mem_eigenspace_iff.mpr ?_, ?_⟩, pos⟩
  · apply Lp.ext
    filter_upwards [hK F, Lp.coeFn_smul (JFIC.gain hh hd ha) F, ae_cell h, rep] with x hk hs hx hf'
    have eqint : (∫ w, kernel h d α x w * F w ∂μ h) = ∫ w, kernel h d α x w * f w ∂μ h :=
      integral_congr_ae (rep.mono fun w hw => congrArg (kernel h d α x w * ·) hw)
    change K F x = _
    rw [hk, eqint, hc f hf.cont x (Ioo_subset_Icc_self hx), he x (Ioo_subset_Icc_self hx), hs]
    change _ = _ * F x
    rw [hf']
  · intro hz
    have : NeBot (ae (μ h)) := ae_neBot.mpr (by simp [μ, Measure.restrict_eq_zero, Real.volume_Ioo, hh.not_ge])
    rw [hz] at pos
    obtain ⟨x, hx, hx'⟩ := (pos.and (Lp.coeFn_zero ℝ 2 (μ h))).exists
    exact hx.ne' hx'

/-- Positivity of the concrete kernel dominates the modulus of its action;
no integrability hypothesis is needed for the integral triangle inequality. -/
private theorem abs_action {h d α : ℝ} {K : CellSpace h →L[ℝ] CellSpace h}
    (hK : Acts d α K) (v : CellSpace h) : ∀ᵐ x ∂μ h, |K v x| ≤ K |v| x := by
  filter_upwards [hK v, hK |v|] with x hx hx'
  rw [hx, hx']
  apply abs_integral_le_integral_abs.trans (le_of_eq (integral_congr_ae ?_))
  filter_upwards [Lp.coeFn_abs v] with w hw
  have hk : 0 ≤ kernel h d α x w := Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le
  rw [abs_mul, abs_of_nonneg hk, hw]

private theorem abs_eigenvalue_le {h d α b s : ℝ} {K : CellSpace h →L[ℝ] CellSpace h}
    (hK : Acts d α K) (hsym : IsSelfAdjoint K) {F : CellSpace h}
    (hF : K F = b • F) (pos : ∀ᵐ x ∂μ h, 0 < F x) (hs : HasEigenvalue K.toLinearMap s) : |s| ≤ b := by
  obtain ⟨v, hv⟩ := hs.exists_hasEigenvector
  let A := |v|
  have hA : ∀ᵐ x ∂μ h, A x = |v x| := Lp.coeFn_abs v
  have intg (X : CellSpace h) : Integrable (fun x => X x * F x) (μ h) := by
    simpa only [Real.inner_apply] using L2.integrable_inner (𝕜 := ℝ) X F
  have pair (X : CellSpace h) : inner ℝ X F = ∫ x, X x * F x ∂μ h := by
    simp only [L2.inner_def, Real.inner_apply]
  have pnn : ∀ᵐ x ∂μ h, 0 ≤ A x * F x := by
    filter_upwards [hA, pos] with x hx hp
    exact mul_nonneg (hx.symm ▸ abs_nonneg _) hp.le
  have ppos : 0 < inner ℝ A F := by
    rw [pair]
    refine lt_of_le_of_ne (integral_nonneg_of_ae pnn) ?_
    intro hz
    have hzero := (integral_eq_zero_iff_of_nonneg_ae pnn (intg A)).mp hz.symm
    apply hv.2
    apply Lp.ext
    filter_upwards [hzero, hA, pos, Lp.coeFn_zero ℝ 2 (μ h)] with x hz' hx hp hz''
    change A x * F x = 0 at hz'
    rw [hz'']
    change v x = 0
    rw [← abs_eq_zero, ← hx]
    exact (mul_eq_zero.mp hz').resolve_right hp.ne'
  have hle : inner ℝ (|s| • A) F ≤ inner ℝ (K A) F := by
    rw [pair, pair]
    apply integral_mono_ae (intg _) (intg _)
    have he : K v = s • v := hv.apply_eq_smul
    filter_upwards [abs_action hK v, hA, Lp.coeFn_smul |s| A, Lp.coeFn_smul s v, pos] with x hl hx h₁ h₂ hp
    apply mul_le_mul_of_nonneg_right _ hp.le
    rw [he, h₂] at hl
    simpa only [h₁, Pi.smul_apply, smul_eq_mul, abs_mul, hx] using hl
  have adj : inner ℝ (K A) F = inner ℝ A (K F) := hsym.isSymmetric A F
  rw [adj, hF, real_inner_smul_right, real_inner_smul_left] at hle
  exact le_of_mul_le_mul_right hle ppos

/-- The greatest eigenvalue and the cell operator norm both equal the physical gain. -/
theorem spectral_of_acts {h d α : ℝ} (hh : 0 < h) (hd : 0 ≤ d) (ha : 0 ≤ α)
    {K : CellSpace h →L[ℝ] CellSpace h} (hK : Acts d α K) (hsym : IsSelfAdjoint K)
    (hcompact : IsCompactOperator K)
    (hc : ∀ f : ℝ → ℝ, ContinuousOn f (Icc 0 h) → ∀ u ∈ Icc 0 h,
      (∫ w, kernel h d α u w * f w ∂μ h) = JFIWeighted.cell h d α f u) :
    IsGreatest {s : ℝ | HasEigenvalue K.toLinearMap s} (JFIC.gain hh hd ha) ∧
    ‖K‖ = JFIC.gain hh hd ha := by
  let b := JFIC.gain hh hd ha
  have hb : 0 < b := JFIC.gain_pos hh hd ha
  obtain ⟨F, hF, pos⟩ := gain_has_positive_vector hh hd ha hK hc
  have eig : HasEigenvalue K.toLinearMap b := hasEigenvalue_of_hasEigenvector hF
  have dom (s : ℝ) (hs : HasEigenvalue K.toLinearMap s) : |s| ≤ b :=
    abs_eigenvalue_le hK hsym hF.apply_eq_smul pos hs
  refine ⟨⟨eig, fun s hs => (le_abs_self s).trans (dom s hs)⟩, ?_⟩
  have rad : spectralRadius ℝ K = (‖b‖₊ : ENNReal) := by
    apply le_antisymm
    · apply iSup₂_le
      intro s hs
      by_cases z : s = 0
      · simp [z]
      apply ENNReal.coe_le_coe.mpr
      change ‖s‖ ≤ ‖b‖
      simpa only [Real.norm_eq_abs, abs_of_pos hb] using dom s ((hcompact.hasEigenvalue_iff_mem_spectrum z).mpr hs)
    · exact le_iSup₂_of_le b ((hcompact.hasEigenvalue_iff_mem_spectrum hb.ne').mp eig) le_rfl
  rw [K.spectralRadius_eq_nnnorm hsym, ENNReal.coe_inj] at rad
  change ‖K‖ = b
  simpa only [coe_nnnorm, Real.norm_eq_abs, abs_of_pos hb] using congrArg ((↑) : NNReal → ℝ) rad

end JFID
