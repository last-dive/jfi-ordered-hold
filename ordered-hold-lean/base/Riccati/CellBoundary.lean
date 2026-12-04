import Riccati.Model

open Set MeasureTheory
open JFIWeighted
noncomputable section
namespace JFIC

variable {h d α b : ℝ} {f : ℝ → ℝ}

/-- Bounds for the two reflection intervals, including exact multiples of the period. -/
theorem cell_remLen_mem (hh : 0 < h) (hd : 0 ≤ d) : remLen h d ∈ Ico 0 h := by
  have hlo := (le_div_iff₀ hh).mp (Nat.floor_le (div_nonneg hd hh.le))
  have hup := (div_lt_iff₀ hh).mp (Nat.lt_floor_add_one (d / h))
  change 0 ≤ d - (⌊d/h⌋₊ : ℝ)*h ∧ d - (⌊d/h⌋₊ : ℝ)*h < h
  constructor <;> linarith

/-- The contribution of the first period is amplified through the remaining time `L`. -/
theorem wprim_period_step (hh : 0 < h) (hc : ContinuousOn f (Icc 0 h)) (L : ℝ) :
    wprim h α f (L+h) = wprim h α f L + Real.exp (α*L) * wprim h α f h := by
  let F := fun t => Real.exp (α*(L+h-t)) * JFI.per h f t
  have head : (∫ t in 0..h, F t) = Real.exp (α*L) * wprim h α f h := by
    unfold wprim
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t _
    dsimp [F]
    rw [← mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have tail : (∫ t in h..(L+h), F t) = wprim h α f L := by
    have sh := intervalIntegral.integral_comp_add_right (a := 0) (b := L) F h
    rw [zero_add] at sh
    rw [← sh]
    apply intervalIntegral.integral_congr
    intro t _
    dsimp [F]
    rw [JFI.per_periodic hh t, show L+h-(t+h) = L-t by ring]
  change (∫ t in 0..(L+h), F t) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (wprim_intervalIntegrable (α := α) hh hc (L+h) 0 h)
    (wprim_intervalIntegrable (α := α) hh hc (L+h) h (L+h)), head, tail, add_comm]

/-- A whole number of periods gives the finite exponential sum (no division by α). -/
theorem wprim_succ_periods (hh : 0 < h) (hc : ContinuousOn f (Icc 0 h)) (n : ℕ) :
    wprim h α f (((n:ℝ)+1)*h) = Q h α n * wprim h α f h := by
  induction n with
  | zero => simp [Q]
  | succ n ih =>
    rw [Nat.cast_succ, show ((n:ℝ)+1+1)*h = ((n:ℝ)+1)*h+h by ring,
      wprim_period_step hh hc, ih]
    simp only [Q, Finset.sum_range_succ (f := fun j : ℕ => Real.exp (α*((j:ℝ)*h))) (n+1),
      Nat.cast_add_one, add_mul]

theorem cell_Q_pos (h α : ℝ) (n : ℕ) : 0 < Q h α n := by
  unfold Q
  exact Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨0, Finset.mem_range.mpr (by omega)⟩

/-- The endpoint law holds for the cell image of any continuous input. -/
theorem boundary_cell (hh : 0 < h) (hf : ContinuousOn f (Icc 0 h)) :
    cell h d α f h - cell h d α f 0 = E h d α * cell h d α f (cut h d) := by
  simp only [cell, add_zero, wprim_period_step hh hf d,
    show d + cut h d = ((JFI.turns h d : ℝ)+1)*h by unfold cut remLen; ring,
    wprim_succ_periods hh hf, E]
  field_simp [(cell_Q_pos h α (JFI.turns h d)).ne']
  ring

theorem cell_boundary {h d α b : ℝ} (hh : 0 < h) (hd : 0 ≤ d) (hb : 0 < b)
    {f : ℝ → ℝ} (hf : Good h f)
    (he : ∀ x ∈ Icc 0 h, cell h d α f x = b*f x) :
    f h - f 0 = E h d α * f (cut h d) := by
  have hr := cell_remLen_mem hh hd
  have hcut : cut h d ∈ Icc 0 h := ⟨sub_nonneg.mpr hr.2.le, sub_le_self _ hr.1⟩
  have H := boundary_cell (d := d) (α := α) hh hf.cont
  rw [he h ⟨hh.le, le_rfl⟩, he 0 ⟨le_rfl, hh.le⟩, he _ hcut] at H
  apply mul_left_cancel₀ hb.ne'
  linear_combination H

end JFIC
