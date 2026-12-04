import Named.Packing
import Named.Partition

open Set MeasureTheory
noncomputable section
namespace JFID

/-- Manuscript Lemma 2. The L¹ representative is tested only inside the open
cell. Even nonnegativity can be dropped. Both Bochner integrals exist. -/
theorem lemmaTwo {h L α : ℝ} (hh : 0<h) (P : Partition h) (F : ℝ → ℝ)
    (hi : IntegrableOn F (Ioo 0 h)) (hm : AntitoneOn F (Ioo 0 h)) (hL : 0≤L) (ha : 0≤α) :
    IntervalIntegrable (fun v => Real.exp (α*(L-v))*P.fill hh F v) volume 0 L ∧
    IntervalIntegrable (fun v => Real.exp (α*(L-v))*F (JFI.phase h v)) volume 0 L ∧
    (∫ v in 0..L, Real.exp (α*(L-v))*P.fill hh F v) ≤
      ∫ v in 0..L, Real.exp (α*(L-v))*F (JFI.phase h v) := by
  have I := lemmaTwo_grid_integrable (P.grid hh) 0 hi hm hL α
  have B := lemmaTwo_grid (P.grid hh) 0 hi hm hL ha
  simpa only [Partition.grid_zero, add_zero, Partition.fill] using And.intro I.1 (And.intro I.2 B)

end JFID
