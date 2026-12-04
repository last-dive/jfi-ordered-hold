import Phase2.Regular

open Set MeasureTheory Filter
open scoped Topology
noncomputable section
namespace JFI180

/-- The same path solves the integral equation on every smaller horizon. -/
theorem SolutionOn.restrict {S : Timing} {x0 u : State} {T U : ℝ} {x : Path}
    (hx : SolutionOn S x0 u U x) (hTU : T ≤ U) : SolutionOn S x0 u T x := by
  have sub : Icc 0 T ⊆ Icc 0 U := Icc_subset_Icc_right hTU
  exact ⟨hx.1.mono sub, fun t ht => hx.2 t (sub ht)⟩

/-- A global physical solution restricts to a solution on any horizon. -/
theorem Solution.restrict {S : Timing} {x0 u : State} {T : ℝ} {x : Path}
    (hx : Solution S x0 u x) : SolutionOn S x0 u T x :=
  ⟨hx.1.mono (fun _ ht => ht.1), fun t ht => hx.2 t ht.1⟩

/-- Uniqueness on smaller horizons makes the chosen local solutions compatible.
The diagonal path thus agrees with a single solution on every compact interval. -/
theorem global_of_local (S : Timing) (x0 u : State)
    (h : ∀ (T : ℝ), 0 ≤ T → ∃ x, SolutionOn S x0 u T x ∧
      ∀ y, SolutionOn S x0 u T y → EqOn y x (Icc 0 T)) :
    ∃ x, Solution S x0 u x ∧ ∀ y, Solution S x0 u y → EqOn y x (Ici 0) := by
  classical
  choose p sol uniq using h
  let x : Path := fun t => if ht : 0 ≤ t then p t ht t else x0
  have same (T : ℝ) (hT : 0 ≤ T) : EqOn x (p T hT) (Icc 0 T) := by
    intro t ht
    have eq := uniq t ht.1 (p T hT) ((sol T hT).restrict ht.2)
    exact (dif_pos ht.1).trans (eq (right_mem_Icc.mpr ht.1)).symm
  have localSol (T : ℝ) (hT : 0 ≤ T) : SolutionOn S x0 u T x := by
    have he := same T hT
    refine ⟨(sol T hT).1.congr he, ?_⟩
    intro t ht
    rw [he ht, (sol T hT).2 t ht]
    congr 1
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le ht.1]
    exact (rhs_eqOn S u he.symm).mono (Icc_subset_Icc_right ht.2)
  refine ⟨x, ⟨?_, fun t ht => (localSol t ht).2 t (right_mem_Icc.mpr ht)⟩, ?_⟩
  · intro t ht
    have hlt : t < t + 1 := lt_add_one t
    have c := (localSol (t+1) (ht.trans hlt.le)).1 t ⟨ht, hlt.le⟩
    apply c.mono_of_mem_nhdsWithin
    exact inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds hlt))
  · intro y hy t ht
    have he := uniq t ht y hy.restrict
    exact (he (right_mem_Icc.mpr ht)).trans ((same t ht) (right_mem_Icc.mpr ht)).symm

end JFI180
