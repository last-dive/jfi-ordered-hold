import Named.CellModel

open Set MeasureTheory
noncomputable section
namespace JFID

/-- Continuous dependence of an explicit integral row in the cell Hilbert norm. -/
structure Rows (h d α : ℝ) where
  row : Icc (0:ℝ) h → CellSpace h
  cont : Continuous row
  spec : ∀ u : Icc (0:ℝ) h, ⇑(row u) =ᵐ[μ h] kernel h d α u

end JFID
