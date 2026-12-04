import JFI.Model

open Set MeasureTheory Filter
noncomputable section
namespace JFI

lemma residual_continuous (m : ℕ) (β : ℝ) : Continuous (residual m β) := by
  unfold residual
  fun_prop

@[simp] lemma residual_zero (m : ℕ) (β : ℝ) : residual m β 0 = -1 := by
  simp [residual]

lemma residual_pi_div_four_nonneg {m : ℕ} {β : ℝ} (h0 : 0 ≤ β) (h1 : β < 1) :
    0 ≤ residual m β (Real.pi / 4) := by
  have hp := Real.pi_pos
  have hq : 0 ≤ Real.pi / 4 := by positivity
  have hu := mul_le_mul_of_nonneg_right (show 1 - 2 * β ≤ 1 by linarith) hq
  have hl := mul_le_mul_of_nonneg_right (show -1 ≤ 1 - 2 * β by linarith) hq
  have hs := Real.sin_le_sin_of_le_of_le_pi_div_two
    (x := (1 - 2 * β) * (Real.pi / 4)) (y := Real.pi / 4)
    (by linarith) (by linarith) (by linarith)
  have hsc : Real.cos (Real.pi / 4) = Real.sin (Real.pi / 4) := by
    rw [Real.cos_pi_div_four, Real.sin_pi_div_four]
  have hs0 := Real.sin_nonneg_of_nonneg_of_le_pi hq (by linarith)
  unfold residual
  rw [hsc]
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) m) hs0]

lemma residual_hasDerivAt (m : ℕ) (β z : ℝ) :
    HasDerivAt (residual m β)
      (2 * ((m : ℝ) + 1) * Real.cos z + Real.sin z -
        Real.cos ((1 - 2 * β) * z) * (1 - 2 * β)) z := by
  unfold residual
  simpa [Pi.sub_def, sub_neg_eq_add] using
    ((((Real.hasDerivAt_sin z).const_mul (2 * ((m : ℝ) + 1))).sub (Real.hasDerivAt_cos z)).sub
      (((hasDerivAt_id z).const_mul (1 - 2 * β)).sin))

lemma residual_strictMonoOn {m : ℕ} {β : ℝ} (h0 : 0 ≤ β) (h1 : β < 1) :
    StrictMonoOn (residual m β) (Icc 0 (Real.pi / 4)) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (residual_continuous _ _).continuousOn
  intro z hz
  obtain ⟨hz0, hzq⟩ := interior_subset hz
  have hp := Real.pi_pos
  have hc := Real.cos_lt_cos_of_nonneg_of_le_pi hz0
    (y := Real.pi / 3) (by linarith) (by linarith)
  rw [Real.cos_pi_div_three] at hc
  have hs := Real.sin_nonneg_of_nonneg_of_le_pi hz0 (by linarith)
  have ha : |1 - 2 * β| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  let c := Real.cos ((1 - 2 * β) * z)
  have hca : |c| ≤ 1 := abs_le.mpr ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
  have hb : c * (1 - 2 * β) ≤ 1 := calc
    _ ≤ |c * (1 - 2 * β)| := le_abs_self _
    _ = |c| * |1 - 2 * β| := abs_mul _ _
    _ ≤ 1 * 1 := mul_le_mul hca ha (abs_nonneg _) zero_le_one
    _ = 1 := one_mul _
  rw [(residual_hasDerivAt m β z).deriv]
  dsimp only [c] at hb
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (show 0 ≤ Real.cos z by linarith)]

theorem root_unique {m : ℕ} {β : ℝ} (h0 : 0 ≤ β) (h1 : β < 1) :
    ∃! z : ℝ, z ∈ Set.Ioc 0 (Real.pi/4) ∧ residual m β z = 0 := by
  have hsign : (0 : ℝ) ∈ Icc (residual m β 0) (residual m β (Real.pi/4)) :=
    ⟨by simp, residual_pi_div_four_nonneg h0 h1⟩
  obtain ⟨z, hz, he⟩ := intermediate_value_Icc (by positivity : 0 ≤ Real.pi / 4)
    (residual_continuous m β).continuousOn hsign
  have hn : z ≠ 0 := by rintro rfl; simp at he
  refine ⟨z, ⟨⟨lt_of_le_of_ne hz.1 hn.symm, hz.2⟩, he⟩, ?_⟩
  rintro y ⟨hy, hey⟩
  exact (residual_strictMonoOn h0 h1).injOn ⟨hy.1.le, hy.2⟩ hz (hey.trans he.symm)

/-- Split the delay into whole cells and a fractional remainder. -/
lemma delay_floor_split {h d : ℝ} (hh : 0 < h) (hd : 0 ≤ d) :
    let m := ⌊d / h⌋₊
    let β := d / h - (m : ℝ)
    0 ≤ β ∧ β < 1 ∧ d = (m : ℝ) * h + β * h := by
  dsimp only
  refine ⟨Nat.zero_le_self_sub_floor (div_nonneg hd hh.le), Nat.self_sub_floor_lt_one _, ?_⟩
  rw [sub_mul, div_mul_cancel₀ _ hh.ne']
  ring

end JFI
