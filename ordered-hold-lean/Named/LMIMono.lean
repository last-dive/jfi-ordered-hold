import Named.LMIQuad

noncomputable section
open Matrix
open scoped Matrix
namespace JFID.CL
variable {m : ℕ} {n : Fin m → ℕ}

theorem lmi_symm (C D P : Mat n) (R : Weights n) (γ : Fin m → ℝ) (α : ℝ)
    (hP : P.IsSymm) (hR : ∀ i, (R i).IsSymm) : (lmi C D P R γ α).IsSymm := by
  change (lmi C D P R γ α)ᵀ = _
  simp only [lmi, transpose_add, fromBlocks_transpose, transpose_mul, transpose_transpose,
    transpose_neg, blockDiagonal'_transpose, transpose_smul, hP.eq, fun i => (hR i).eq,
    Matrix.mul_assoc, add_comm]

theorem lmi_gquad_mono (R : Weights n) (g G : Fin m → ℝ) (hR : ∀ i, (R i).PosSemidef)
    (hg : ∀ i, 0 ≤ g i) (hle : ∀ i, g i ≤ G i) (v : Vec n) :
    gquad R g v ≤ gquad R G v := by
  apply Finset.sum_le_sum; intro i _
  apply mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hg i) (hle i) 2)
  simpa [quad] using (hR i).dotProduct_mulVec_nonneg (fun j => v ⟨i,j⟩)

/-- Decreasing the link radii preserves strict feasibility with the same P and R. -/
theorem lmi_mono (C D P : Mat n) (R : Weights n) (g G : Fin m → ℝ) (α : ℝ)
    (hP : P.PosDef) (hR : ∀ i, (R i).PosDef) (hg : ∀ i, 0 ≤ g i) (hle : ∀ i, g i ≤ G i)
    (hL : (-lmi C D P R G α).PosDef) : (-lmi C D P R g α).PosDef := by
  have hs := isHermitian_iff_isSymm.mp hP.isHermitian
  apply PosDef.of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.mpr
    (lmi_symm C D P R g α hs (fun i => isHermitian_iff_isSymm.mp (hR i).isHermitian)).neg)
  intro z hz
  let X : Vec n := z ∘ Sum.inl
  let v : Vec n := z ∘ Sum.inr
  have he : Sum.elim X v = z := Sum.elim_comp_inl_inr z
  have hq : quad (lmi C D P R G α) (Sum.elim X v) < 0 := by
    simpa [he, quad, neg_mulVec, dotProduct_neg] using hL.dotProduct_mulVec_pos hz
  suffices h : quad (lmi C D P R g α) (Sum.elim X v) < 0 by
    simpa [he, quad, neg_mulVec, dotProduct_neg] using h
  rw [lmi_quad _ _ _ _ _ _ hs] at hq ⊢
  linarith only [hq, lmi_gquad_mono R g G (fun i => (hR i).posSemidef) hg hle (C *ᵥ X + D *ᵥ v)]

end JFID.CL
