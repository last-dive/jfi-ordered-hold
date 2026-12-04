import JFI.Window
import JFI.Sharp

open Set MeasureTheory Filter
noncomputable section
namespace JFI.TimingTest

/-- The first four samples all arrive at time 4. The first delay is three full
    sampling gaps; the three empty holding intervals are intentional. -/
def ties : Schedule 1 3 where
  s k := (k:ℝ)+1
  a k := max 4 ((k:ℝ)+1)
  s0 := by norm_num
  inc := by
    intro i j hij
    exact add_lt_add_of_lt_of_le (by exact_mod_cast hij) le_rfl
  gap := by intro k; push_cast; linarith
  unbounded := (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds
  after := fun _ => le_max_right _ _
  deadline := by intro k; apply max_le <;> linarith [Nat.cast_nonneg (α := ℝ) k]
  ordered := by
    intro i j hij
    exact max_le_max le_rfl (add_le_add (by exact_mod_cast hij) le_rfl)

theorem ties_original : Original 1 0 4 ties := by
  refine ⟨?_, fun k => sub_nonneg.mpr (ties.after k), ?_, ?_⟩
  · intro k; change 1 ≤ ((k+1:ℕ):ℝ)+1-((k:ℝ)+1); push_cast; linarith
  all_goals norm_num [ties]

theorem ties_startup : ties.window (7/2) = ∅ := ties.window_before (by norm_num [ties])

theorem ties_latest : ties.window (9/2) = Ioc 4 (9/2 : ℝ) := by
  have h := ties.window_holding 3 (t := 9/2) (by norm_num [ties, Set.mem_Ico])
  norm_num [ties] at h ⊢
  exact h
end JFI.TimingTest
