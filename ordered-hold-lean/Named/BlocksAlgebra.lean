import Named.ClosedModel
import Mathlib.Analysis.Matrix.Order

noncomputable section
open Set MeasureTheory Matrix
open scoped Matrix MatrixOrder
namespace JFID.CL

variable {m : ℕ} {n : Fin m → ℕ}

/-- Each row lives entirely within one schedule block. -/
def blockRow (i : Fin m) (r : Fin (n i) → ℝ) : Vec n →L[ℝ] ℝ :=
  ∑ j, r j • ContinuousLinearMap.proj ⟨i,j⟩

theorem blockRow_apply (i : Fin m) (r : Fin (n i) → ℝ) (v : Vec n) :
    blockRow i r v = ∑ j, r j * v ⟨i,j⟩ := by
  simp [blockRow]

theorem blocks_gram (R : Weights n) (hR : ∀ i, (R i).PosSemidef) :
    ∃ Q : Weights n, ∀ i, R i = (Q i)ᵀ * Q i := by
  classical
  choose Q h using fun i => CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (hR i).nonneg
  exact ⟨Q, fun i => by simpa only [Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial] using h i⟩

theorem blocks_quad_rows {R Q : Weights n} (i : Fin m) (h : R i = (Q i)ᵀ * Q i) (v : Vec n) :
    quad (R i) (fun j => v ⟨i,j⟩) = ∑ k, (blockRow i (Q i k) v)^2 := by
  rw [h, quad, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  simp only [dotProduct, mulVec, blockRow_apply, sq]

theorem blockRow_memLp {v : ℝ → Vec n} {μ : Measure ℝ} (i : Fin m) (r : Fin (n i) → ℝ)
    (hv : ∀ j, MemLp (fun t => v t j) 2 μ) : MemLp (fun t => blockRow i r (v t)) 2 μ := by
  simp only [blockRow_apply]
  exact memLp_finsetSum Finset.univ fun j _ => (hv ⟨i,j⟩).const_mul (r j)

theorem blockRow_sq_int {v : ℝ → Vec n} {T : ℝ} (hT : 0 ≤ T) (i : Fin m) (r : Fin (n i) → ℝ)
    (hv : ∀ j, MemLp (fun t => v t j) 2 (volume.restrict (Icc 0 T))) :
    IntervalIntegrable (fun t => (blockRow i r (v t))^2) volume 0 T :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le hT).2 (blockRow_memLp i r hv).integrable_sq

/-- Commute both finite row sums and arbitrary scalar block weights through the integral. -/
theorem blocks_integral_rows {R Q : Weights n} (h : ∀ i, R i = (Q i)ᵀ * Q i)
    (w : Fin m → ℝ) {v : ℝ → Vec n} {T : ℝ} (hT : 0 ≤ T)
    (hv : ∀ j, MemLp (fun t => v t j) 2 (volume.restrict (Icc 0 T))) :
    (∫ t in 0..T, ∑ i, w i * quad (R i) (fun j => v t ⟨i,j⟩)) =
      ∑ i, ∑ k, w i * ∫ t in 0..T, (blockRow i (Q i k) (v t))^2 := by
  simp_rw [blocks_quad_rows _ (h _) (v _), Finset.mul_sum]
  have hi (i : Fin m) (k : Fin (n i)) := (blockRow_sq_int hT i (Q i k) hv).const_mul (w i)
  rw [intervalIntegral.integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro i _
    rw [intervalIntegral.integral_finsetSum fun k _ => hi i k]
    simp only [intervalIntegral.integral_const_mul]
  · intro i _
    exact ⟨integrable_finsetSum _ (fun k _ => (hi i k).1),
      integrable_finsetSum _ (fun k _ => (hi i k).2)⟩

end JFID.CL
