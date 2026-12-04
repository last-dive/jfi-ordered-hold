import Riccati.Main

open Set MeasureTheory
noncomputable section
namespace JFID

/-- Lebesgue measure on the open real cell, with no endpoint data. -/
def μ (h : ℝ) : Measure ℝ := volume.restrict (Ioo 0 h)
instance (h : ℝ) : IsFiniteMeasure (μ h) := by
  unfold μ; exact isFiniteMeasure_restrict.mpr (by simp [Real.volume_Ioo])
abbrev CellSpace (h : ℝ) := Lp ℝ 2 (μ h)

/-- Reindex j = k+1 in manuscript (4); an empty range contributes zero. -/
def kernel (h d α u w : ℝ) : ℝ := ∑ k ∈ Finset.range ⌊(u+w+d)/h⌋₊,
  Real.exp (α*(u+w+d-((k:ℝ)+1)*h))

def Acts {h : ℝ} (d α : ℝ) (K : CellSpace h →L[ℝ] CellSpace h) : Prop :=
  ∀ f : CellSpace h, ∀ᵐ u ∂μ h, K f u = ∫ w, kernel h d α u w * f w ∂μ h

end JFID
