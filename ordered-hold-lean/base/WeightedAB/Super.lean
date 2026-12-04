import WeightedAB.Cell
import WeightedAB.Smoothing
import WeightedAB.SuperAlg

open Set MeasureTheory Filter
open scoped ENNReal Topology
noncomputable section
namespace JFIWeighted

/-- A finite supersolution for the actual weighted cell operator at every strict
upper bound for its gain on good profiles. No eigenfunction is needed. -/
theorem finite_super {h d α b L : ℝ} (hh : 0 < h) (hd : 0 ≤ d) (ha : 0 ≤ α)
    (hb : 0 ≤ b) (hl : b < L)
    (hbcell : ∀ f, Good h f → cellNorm h (cell h d α f) ≤ b * cellNorm h f) :
    ∃ φ, Good h φ ∧ (∀ x ∈ Icc 0 h, 1 ≤ φ x) ∧
      ∀ x ∈ Icc 0 h, cell h d α φ x ≤ L * φ x := by
  obtain ⟨C, hC, hs⟩ := smoothing hh hd ha
  exact finite_neumann_super (cell h d α) hb hl hC
    (fun _ hf => cell_good hh hd ha hf)
    (fun _ _ hf hg => cell_add hh hf.cont hg.cont)
    (fun c _ x => cell_smul c x) hbcell hs

end JFIWeighted
