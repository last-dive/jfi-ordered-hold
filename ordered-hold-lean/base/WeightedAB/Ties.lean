import WeightedAB.Model

open Set MeasureTheory Filter
open scoped ENNReal Topology
noncomputable section
namespace JFIWeighted

/- Several packets take effect at the same time. The last of them in source
   order determines the sample used on the following nonempty hold. -/
def ties : JFI.Schedule 1 (3/2) where
  s k := 1+(k:ℝ)/4
  a k := max (5/2) (1+(k:ℝ)/4+1/5)
  s0 := by norm_num
  inc := by intro a b hab; dsimp; have h : (a:ℝ) < b := by exact_mod_cast hab
            linarith
  gap := by intro k; push_cast; linarith
  unbounded := by
    simpa only [mul_one_div,add_comm (1:ℝ)] using
      ((tendsto_natCast_atTop_atTop (R:=ℝ)).atTop_mul_const (by norm_num : (0:ℝ)<1/4)).atTop_add (tendsto_const_nhds (x:=(1:ℝ)))
  after := fun k => (show 1+(k:ℝ)/4 ≤ 1+(k:ℝ)/4+1/5 by linarith).trans (le_max_right _ _)
  deadline := by intro k; apply max_le <;> linarith [Nat.cast_nonneg (α:=ℝ) k]
  ordered := by intro a b hab; apply max_le_max le_rfl; have h : (a:ℝ) ≤ b := by exact_mod_cast hab
                linarith

theorem ties_legal : JFI.Original (1/4) (1/5) 3 ties := by
  refine ⟨?_,?_,?_,?_⟩
  · intro k; dsimp [ties]; push_cast; linarith
  · intro k; dsimp [ties]; linarith [le_max_right (5/2 : ℝ) (1+(k:ℝ)/4+1/5)]
  all_goals norm_num [ties]

theorem ties_first_six (k : ℕ) (hk : k < 6) : ties.a k = 5/2 := by
  have hk' : (k:ℝ) ≤ 5 := by exact_mod_cast (show k ≤ 5 by omega)
  exact max_eq_left (by linarith)

theorem ties_seventh : ties.a 6 = 27/10 := by norm_num [ties]

theorem ties_active {t : ℝ} (ht : t ∈ Ico (5/2) (27/10)) : ties.window t = Ioc (9/4) t := by
  have hm : t ∈ Ico (ties.a 5) (ties.a (5+1)) := by norm_num [ties] at *; exact ht
  rw [ties.window_holding 5 hm, show ties.s 5 = 9/4 by norm_num [ties]]

end JFIWeighted
