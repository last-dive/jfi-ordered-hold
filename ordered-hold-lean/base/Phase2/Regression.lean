import Phase2.Main

open Set MeasureTheory
noncomputable section
namespace JFI180

/-- Omission of the independently initialized holds from the initial size would be false.
    A solution starting with zero state and held vector (1,0) cannot remain identically zero. -/
theorem initial_hold_matters : ∃ x : Path, PhysicalSolution asynchronousTest 0 (1,0) x ∧
    ∃ t ∈ Ici (0:ℝ), x t ≠ 0 := by
  obtain ⟨x,hx,_⟩ := wellposed asynchronousTest 0 (1,0)
  refine ⟨x,(physical_iff _ _ _ _).mpr hx,?_⟩
  by_contra! hz
  have hfield (s : ℝ) (hs : s ∈ Icc (0:ℝ) (1/10)) : rhs asynchronousTest (1,0) x s = (-1,0) := by
    have hslow : s < asynchronousTest.one.a 0 := lt_of_le_of_lt hs.2 (by norm_num [asynchronousTest,slowTies])
    have hfast : s < asynchronousTest.two.a 0 := lt_of_le_of_lt hs.2 (by norm_num [asynchronousTest,JFI.uniform])
    simp only [rhs,heldPair,held_before _ _ _ hslow,held_before _ _ _ hfast,hz s hs.1]
    norm_num [plant]
  have hi := hx.2 (1/10) (by norm_num)
  rw [hz _ (by norm_num : (1/10 : ℝ) ∈ Ici 0)] at hi
  have hcong : (∫ s in (0:ℝ)..1/10, rhs asynchronousTest (1,0) x s) = ∫ _s in (0:ℝ)..1/10, ((-1,0):State) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1/10)]
    exact hfield
  rw [hcong, intervalIntegral.integral_const] at hi
  have h := congrArg Prod.fst hi
  norm_num at h

end JFI180
