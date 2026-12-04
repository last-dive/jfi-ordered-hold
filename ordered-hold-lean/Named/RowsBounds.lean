import Named.RowModel
import Mathlib.MeasureTheory.Function.Floor

open Set MeasureTheory
noncomputable section
namespace JFID

/-- Group the sum by its countably-valued length to obtain joint measurability. -/
theorem kernel_meas (h d α : ℝ) : Measurable (fun z : ℝ × ℝ => kernel h d α z.1 z.2) := by
  have hf : Measurable (fun p : (ℝ × ℝ) × ℕ => ∑ k ∈ Finset.range p.2,
      Real.exp (α*(p.1.1+p.1.2+d-((k:ℝ)+1)*h))) := by
    apply measurable_from_prod_countable_left
    intro n
    dsimp only
    fun_prop
  have hlen : Measurable (fun z : ℝ × ℝ => ⌊(z.1+z.2+d)/h⌋₊) := by
    apply Measurable.nat_floor
    fun_prop
  exact hf.comp (measurable_id.prodMk hlen)

theorem kernel_bound {h d α : ℝ} (hh : 0 < h) (hd : 0 ≤ d) (ha : 0 ≤ α) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ u ∈ Icc 0 h, ∀ w ∈ Icc 0 h, |kernel h d α u w| ≤ M := by
  let N := ⌊(2*h+d)/h⌋₊
  let B := Real.exp (α*(2*h+d))
  have hB : 0 ≤ B := (Real.exp_pos _).le
  refine ⟨(N:ℝ)*B + d, add_nonneg (by positivity) hd, ?_⟩
  intro u hu w hw
  have hs : u+w+d ≤ 2*h+d := by linarith [hu.2, hw.2]
  have hn : ⌊(u+w+d)/h⌋₊ ≤ N := Nat.floor_mono (div_le_div_of_nonneg_right hs hh.le)
  unfold kernel
  rw [abs_of_nonneg (Finset.sum_nonneg (fun _ _ => (Real.exp_pos _).le))]
  calc
    _ ≤ ∑ _k ∈ Finset.range ⌊(u+w+d)/h⌋₊, B := by
      apply Finset.sum_le_sum
      intro k _
      apply Real.exp_le_exp.mpr
      apply mul_le_mul_of_nonneg_left _ ha
      have : 0 ≤ ((k:ℝ)+1)*h := by positivity
      linarith
    _ = (⌊(u+w+d)/h⌋₊:ℝ)*B := by simp
    _ ≤ (N:ℝ)*B := mul_le_mul_of_nonneg_right (by exact_mod_cast hn) hB
    _ ≤ _ := le_add_of_nonneg_right hd

end JFID
