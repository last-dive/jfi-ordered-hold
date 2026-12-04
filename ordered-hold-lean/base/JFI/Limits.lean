import JFI.Sharp

open Set MeasureTheory Filter
noncomputable section
namespace JFI

/-- Recover both parts of a delay from an explicit whole-cell and fractional-cell count. -/
theorem turns_fraction_of_cell_count {h β : ℝ} (hh : 0 < h) (m : ℕ)
    (hβ : 0 ≤ β) (hβ' : β < 1) :
    turns h (((m : ℝ) + β) * h) = m ∧ fraction h (((m : ℝ) + β) * h) = β := by
  have ht : turns h (((m : ℝ) + β) * h) = m := by
    rw [turns, mul_div_cancel_right₀ _ hh.ne', Nat.floor_eq_iff (by positivity)]
    exact ⟨by linarith, by linarith⟩
  simp [ht, fraction, hh.ne']

/-- On the physical branch the equation `c sin z = cos z` has the arctangent solution. -/
private theorem arctan_branch {c : ℝ} (hc : 1 ≤ c) :
    let z := Real.arctan (1 / c)
    z ∈ Ioc 0 (Real.pi / 4) ∧ c * Real.sin z = Real.cos z := by
  dsimp only
  have hc' : 0 < c := zero_lt_one.trans_le hc
  refine ⟨⟨Real.arctan_pos.mpr (by positivity), ?_⟩, ?_⟩
  · rw [← Real.arctan_one]
    exact Real.arctan_mono ((div_le_one hc').mpr hc)
  · have ht := Real.tan_arctan (1 / c)
    rw [Real.tan_eq_sin_div_cos] at ht
    have he := (div_eq_div_iff (Real.cos_arctan_pos _).ne' hc'.ne').mp ht
    linarith

/-- Whole-cell delay: the residual reduces to `(2m+1) sin z - cos z`. -/
theorem isSharpRoot_nat_mul {h : ℝ} (hh : 0 < h) (m : ℕ) :
    IsSharpRoot h ((m : ℝ) * h) (Real.arctan (1 / (2 * (m : ℝ) + 1))) := by
  obtain ⟨ht, hf⟩ := turns_fraction_of_cell_count hh m (β := 0) le_rfl zero_lt_one
  simp only [add_zero] at ht hf
  obtain ⟨hz, he⟩ := arctan_branch (c := 2 * (m : ℝ) + 1) (by linarith [Nat.cast_nonneg (α := ℝ) m])
  refine ⟨hz, ?_⟩
  simp only [ht, hf, residual, mul_zero, sub_zero, one_mul]
  linarith

/-- Identification of the unique chosen physical root at integer delay ratios. -/
theorem sharpRoot_nat_mul {h : ℝ} (hh : 0 < h) (m : ℕ) :
    sharpRoot h ((m : ℝ) * h) hh (by positivity) = Real.arctan (1 / (2 * (m : ℝ) + 1)) :=
  (unique_sharp_root hh (by positivity)).unique (sharpRoot_spec hh _) (isSharpRoot_nat_mul hh m)

/-- Actual induced norm of the legal uniform schedule at integer delay ratios. -/
theorem uniform_norm_nat_mul {h : ℝ} (hh : 0 < h) (m : ℕ) :
    ‖link hh (by positivity) (uniform h ((m : ℝ) * h) hh (by positivity))‖ =
      h / (2 * Real.arctan (1 / (2 * (m : ℝ) + 1))) :=
  uniform_norm_eq hh (by positivity) (isSharpRoot_nat_mul hh m)

theorem sharpRoot_zero_delay {h : ℝ} (hh : 0 < h) :
    sharpRoot h 0 hh le_rfl = Real.pi / 4 := by
  simpa using sharpRoot_nat_mul hh 0

/-- At zero delay the endpoint root is admissible and gives the exact Volterra norm. -/
theorem uniform_norm_zero_delay {h : ℝ} (hh : 0 < h) :
    ‖link hh le_rfl (uniform h 0 hh le_rfl)‖ = 2 * h / Real.pi := by
  have hz : IsSharpRoot h 0 (Real.pi / 4) := sharpRoot_zero_delay hh ▸ sharpRoot_spec hh le_rfl
  rw [uniform_norm_eq hh le_rfl hz]
  ring

/-- Half-integer delay: the last sine term vanishes identically. -/
theorem isSharpRoot_half_cell {h : ℝ} (hh : 0 < h) (m : ℕ) :
    IsSharpRoot h (((m : ℝ) + 1/2) * h) (Real.arctan (1 / (2 * ((m : ℝ) + 1)))) := by
  obtain ⟨ht, hf⟩ := turns_fraction_of_cell_count hh m (β := 1/2) (by norm_num) (by norm_num)
  obtain ⟨hz, he⟩ := arctan_branch (c := 2 * ((m : ℝ) + 1)) (by linarith [Nat.cast_nonneg (α := ℝ) m])
  refine ⟨hz, ?_⟩
  rw [ht, hf, residual, he, sub_self, show (1 : ℝ) - 2 * (1/2) = 0 by norm_num]
  simp

theorem uniform_norm_half_cell {h : ℝ} (hh : 0 < h) (m : ℕ) :
    ‖link hh (by positivity) (uniform h (((m : ℝ) + 1/2) * h) hh (by positivity))‖ =
      h / (2 * Real.arctan (1 / (2 * ((m : ℝ) + 1)))) :=
  uniform_norm_eq hh (by positivity) (isSharpRoot_half_cell hh m)

end JFI
