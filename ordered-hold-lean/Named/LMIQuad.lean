import Named.ClosedModel

noncomputable section
open Matrix
open scoped Matrix
namespace JFID.CL
variable {m : ℕ} {n : Fin m → ℕ}

/-- The sigma-indexed diagonal matrix acts separately in each link. -/
theorem lmi_block_mulVec (R : Weights n) (v : Vec n) (i : Fin m) (k : Fin (n i)) :
    (blockDiagonal' R *ᵥ v) ⟨i,k⟩ = (R i *ᵥ (fun j => v ⟨i,j⟩)) k := by
  simp only [mulVec, dotProduct, Fintype.sum_sigma]
  rw [Fintype.sum_eq_single i]
  · simp [blockDiagonal'_apply_eq]
  · intro a ha
    simp [blockDiagonal'_apply_ne _ _ _ (Ne.symm ha)]

theorem lmi_block_quad (R : Weights n) (v : Vec n) :
    quad (blockDiagonal' R) v = bquad R v := by
  unfold bquad quad
  simp only [dotProduct, Fintype.sum_sigma, lmi_block_mulVec]

theorem lmi_gain_quad (R : Weights n) (γ : Fin m → ℝ) (v : Vec n) :
    quad (blockDiagonal' (fun i => (γ i ^ 2) • R i)) v = gquad R γ v := by
  rw [lmi_block_quad]; simp [bquad, gquad, quad, smul_mulVec]

private theorem quad_congruence {ι κ : Type*} [Fintype ι] [Fintype κ]
    (Y : Matrix κ ι ℝ) (S : Matrix κ κ ℝ) (z : ι → ℝ) :
    z ⬝ᵥ ((Yᵀ * S * Y) *ᵥ z) = quad S (Y *ᵥ z) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_transpose_mulVec, dotProduct_comm]; rfl

/-- Exact evaluation of the paper matrix, before imposing strict negativity. -/
theorem lmi_quad (C D P : Mat n) (R : Weights n) (γ : Fin m → ℝ) (α : ℝ)
    (hP : P.IsSymm) (X v : Vec n) :
    quad (lmi C D P R γ α) (Sum.elim X v) =
      flowV P α X (C *ᵥ X + D *ᵥ v) + gquad R γ (C *ᵥ X + D *ᵥ v) - bquad R v := by
  have hswap (y : Vec n) : (P *ᵥ X) ⬝ᵥ y = X ⬝ᵥ (P *ᵥ y) := by
    rw [dotProduct_comm, ← dotProduct_transpose_mulVec, hP.eq]
  rw [quad, lmi, add_mulVec, dotProduct_add, quad_congruence, fromCols_mulVec_sumElim,
    lmi_gain_quad, fromBlocks_mulVec, sumElim_dotProduct_sumElim]
  change (X ⬝ᵥ (_ *ᵥ X + _ *ᵥ v) + v ⬝ᵥ (_ *ᵥ X + _ *ᵥ v)) + _ = _
  simp only [add_mulVec, ← mulVec_mulVec, dotProduct_add, dotProduct_transpose_mulVec, hswap,
    neg_mulVec, dotProduct_neg, smul_mulVec, one_mulVec, mulVec_add, flowV]
  rw [← lmi_block_quad]; unfold quad
  ring

theorem lmi_diss (C D P : Mat n) (R : Weights n) (γ : Fin m → ℝ) (α : ℝ)
    (hP : P.PosDef) (hL : (-lmi C D P R γ α).PosDef) (X v : Vec n) :
    flowV P α X (C *ᵥ X + D *ᵥ v) + gquad R γ (C *ᵥ X + D *ᵥ v) - bquad R v ≤ 0 := by
  rw [← lmi_quad C D P R γ α (isHermitian_iff_isSymm.mp hP.isHermitian)]
  simpa [quad, neg_mulVec, dotProduct_neg] using hL.posSemidef.dotProduct_mulVec_nonneg (Sum.elim X v)

end JFID.CL
