import Named.ClosedModel

noncomputable section
open Set Matrix
open scoped Matrix

namespace JFID
open JFIWeighted

/-- The constant unit template at zero weight bounds the physical uniform gain by the maximum age. -/
theorem gain_age {h d : ℝ} (hh : 0 < h) (hd : 0 ≤ d) :
    JFIC.gain hh hd (le_refl 0) ≤ h + d := by
  have hc := add_nonneg hh.le hd
  apply (half_norm_le_iff hh hd (le_refl 0) _ hc).2
  apply schedule_gain_of_super hh hd (le_refl 0) hc (fun _ => 1)
  · exact ⟨continuousOn_const, fun _ _ _ _ _ => le_rfl, fun _ _ => zero_le_one⟩
  · exact fun _ _ => le_rfl
  · intro x hx
    simpa [cell, wprim, JFI.per, add_comm] using add_le_add_left hx.2 d

/-- Age bounds exponential inflation relative to the *actual* zero-weight norm. -/
theorem gain_inflate {h d η : ℝ} (hh : 0 < h) (hd : 0 ≤ d) (hη : 0 ≤ η) :
    JFIC.gain hh hd hη ≤ Real.exp (η * (h + d)) * JFIC.gain hh hd (le_refl 0) := by
  let U := JFI.uniform h d hh hd
  have hu : JFI.IsGain U (JFIC.gain hh hd (le_refl 0)) := by
    simpa only [WGain, JFI.IsGain, raw_zero, JFIC.gain, U] using half_gain_norm hh hd (le_refl 0) U
  have hw := coarse_gain U hη hu
  exact (half_norm_le_iff hh hd hη U hw.1).2 hw

namespace CL

/-- Uniform two-sided storage constants, chosen independently of the trajectory or schedule. -/
theorem storage_bounds {m : ℕ} {n : Fin m → ℕ} {P : Mat n} (hP : P.PosDef) :
    ∃ a > (0 : ℝ), ∃ b ≥ (0 : ℝ), ∀ x : Vec n,
      a * (euc x)^2 ≤ quad P x ∧ quad P x ≤ b * (euc x)^2 := by
  classical
  cases isEmpty_or_nonempty (Idx n) with
  | inl hempty =>
    exact ⟨1, zero_lt_one, 0, le_rfl, fun x => by simp [quad, dotProduct, euc]⟩
  | inr hidx =>
    let E := EuclideanSpace ℝ (Idx n)
    let Q : E → ℝ := fun z => quad P z.ofLp
    let S := Metric.sphere (0 : E) 1
    have hS : IsCompact S := isCompact_sphere _ _
    have hne : S.Nonempty := NormedSpace.sphere_nonempty.mpr zero_le_one
    have hcont : Continuous Q := by
      change Continuous (fun z : EuclideanSpace ℝ (Idx n) =>
        ∑ i, z i * ∑ j, P i j * z j)
      exact continuous_finsetSum _ fun i _ => (PiLp.continuous_apply _ _ i).mul
        (continuous_finsetSum _ fun j _ => continuous_const.mul (PiLp.continuous_apply _ _ j))
    have hpos (z : E) (hz : z ∈ S) : 0 < Q z := by
      have hz' := mem_sphere_zero_iff_norm.mp hz
      have hvec : z.ofLp ≠ 0 := by
        intro he
        have : z = 0 := WithLp.ofLp_injective 2 (show z.ofLp = (0 : E).ofLp from he)
        simp [this] at hz'
      simpa [Q, quad] using hP.dotProduct_mulVec_pos hvec
    obtain ⟨lo, hlo, hmin⟩ := hS.exists_isMinOn hne hcont.continuousOn
    obtain ⟨hi, hhi, hmax⟩ := hS.exists_isMaxOn hne hcont.continuousOn
    refine ⟨Q lo, hpos lo hlo, Q hi, (hpos hi hhi).le, fun x => ?_⟩
    let z : E := WithLp.toLp 2 x
    by_cases hx : x = 0
    · simp [hx, quad, euc]
    have hz : z ≠ 0 := fun he => hx (congrArg WithLp.ofLp he)
    have hr := norm_pos_iff.mpr hz
    have hs : (‖z‖⁻¹ : ℝ) • z ∈ S := mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm hz)
    have heuc : (euc x)^2 = ‖z‖^2 := by
      rw [EuclideanSpace.real_norm_sq_eq, euc, Real.sq_sqrt (by positivity)]
    have hscale : Q ((‖z‖⁻¹ : ℝ) • z) = quad P x / ‖z‖^2 := by
      change quad P (‖z‖⁻¹ • x) = _
      rw [quad, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul]
      simp only [smul_eq_mul, quad, div_eq_mul_inv]
      ring
    have h₁ : Q lo ≤ Q (‖z‖⁻¹ • z) := hmin hs
    have h₂ : Q (‖z‖⁻¹ • z) ≤ Q hi := hmax hs
    rw [hscale] at h₁ h₂
    rw [heuc]
    exact ⟨(le_div_iff₀ (sq_pos_of_pos hr)).mp h₁, (div_le_iff₀ (sq_pos_of_pos hr)).mp h₂⟩

end CL
end JFID
