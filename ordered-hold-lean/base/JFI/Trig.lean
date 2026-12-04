import JFI.Model

open Set MeasureTheory Filter

noncomputable section
namespace JFI

/-- Normalization denominators and endpoint matching for the two reflected pieces. -/
theorem endpoint_match {m : ℕ} {β z : ℝ} (hz : 0 < z) (hzπ : z ≤ Real.pi / 4)
    (hβ : 0 ≤ β) (hβ1 : β < 1) (hr : residual m β z = 0) :
    0 < Real.cos ((1-β)*z) + Real.sin ((1-β)*z) ∧
    0 < Real.cos (β*z) - Real.sin (β*z) ∧
    ((m : ℝ)+1) * ((Real.cos (β*z) + Real.sin (β*z))/(Real.cos (β*z) - Real.sin (β*z)) -
      (Real.cos ((1-β)*z) - Real.sin ((1-β)*z))/(Real.cos ((1-β)*z) + Real.sin ((1-β)*z))) = 1 := by
  let A := (1-β)*z
  let B := β*z
  have hAB : A + B = z := by dsimp [A, B]; ring
  have hdiff : A - B = (1-2*β)*z := by dsimp [A, B]; ring
  have hA : 0 < A := mul_pos (sub_pos.mpr hβ1) hz
  have hB : 0 ≤ B := mul_nonneg hβ hz.le
  have hdenA : 0 < Real.cos A + Real.sin A := by
    apply add_pos_of_pos_of_nonneg
    · exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    · exact Real.sin_nonneg_of_nonneg_of_le_pi hA.le (by linarith [Real.pi_pos])
  have hdenB : 0 < Real.cos B - Real.sin B := by
    rw [sub_pos, ← Real.sin_pi_div_two_sub B]
    apply Real.sin_lt_sin_of_lt_of_le_pi_div_two <;> linarith [Real.pi_pos]
  refine ⟨hdenA, hdenB, ?_⟩
  change ((m : ℝ)+1) * ((Real.cos B + Real.sin B)/(Real.cos B - Real.sin B) -
      (Real.cos A - Real.sin A)/(Real.cos A + Real.sin A)) = 1
  -- Rewrite the root condition at the sum and difference angles before clearing fractions.
  unfold residual at hr
  rw [← hdiff, ← hAB, Real.sin_add, Real.cos_add, Real.sin_sub] at hr
  field_simp [hdenA.ne', hdenB.ne']
  linear_combination hr

end JFI
