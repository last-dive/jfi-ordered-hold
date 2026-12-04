import Named.Feedback

/-! Corollary 4 with one two-coordinate clock: B = P = I, K = D = I/4, C = A + D = -I.
The source gaps may vary in [1/16, 1/8]; only the delay is fixed to zero. -/
noncomputable section
open Matrix Set
open scoped Matrix
namespace JFID.CL.ClosedTests

abbrev n : Fin 1 → ℕ := fun _ => 2
def R : Weights n := fun _ => !![2, 1; 1, 2]
def D : Mat n := (1/4 : ℝ) • (1 : Mat n)
def A : Mat n := -1 - D
abbrev γ : Fin 1 → ℝ := fun _ => 1/4

theorem feedback_nonzero : D ≠ 0 := by
  intro h
  have := congrArg (fun M : Mat n => M ⟨0,0⟩ ⟨0,0⟩) h
  norm_num [D] at this

theorem cross_weight : R 0 0 1 = 1 := rfl

private theorem symmR (i) : (R i).IsSymm := by
  ext j k; fin_cases j <;> fin_cases k <;> rfl

private theorem energy_pos {ι : Type*} [Fintype ι] (w : ι → ℝ) (hw : w ≠ 0) : 0 < ∑ j, w j ^ 2 := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hw
  exact Finset.sum_pos' (fun k _ => sq_nonneg (w k)) ⟨j, Finset.mem_univ _, sq_pos_of_ne_zero hj⟩

theorem weight_pd (i) : (R i).PosDef := by
  apply PosDef.of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.mpr (symmR i))
  intro w hw
  simp [R, dotProduct, mulVec, Fin.sum_univ_two]
  have h := energy_pos w hw
  rw [Fin.sum_univ_two] at h
  nlinarith only [h, sq_nonneg (w 0 + w 1)]

def budget : Budget 1 where
  h := fun _ => 1/8
  l := fun _ => 1/16
  d := fun _ => 0
  δ := fun _ => 0
  H := 1/8
  hl := by intro; norm_num
  lh := by intro; norm_num
  hδ := by intro; norm_num
  δd := by intro; norm_num
  startup := by intro; norm_num

theorem regular_legal : ∃ S : Sched budget, Legal budget S :=
  ⟨fun i => JFI.uniform _ _ (budget.hh i) (budget.hd i), fun i =>
    JFI.uniform_original (budget.hh i) (budget.hd i) (budget.lh i) (budget.δd i) (budget.startup i)⟩

private theorem radius_le {α : ℝ} (ha : 0 ≤ α) (hb : α ≤ 1/4) (i) : radius budget α ha i ≤ γ i := by
  apply (gain_inflate (budget.hh i) (budget.hd i) ha).trans
  apply (mul_le_mul_of_nonneg_left (gain_age (budget.hh i) (budget.hd i)) (Real.exp_pos _).le).trans
  change Real.exp (α*(1/8+0)) * (1/8+0) ≤ 1/4
  have h := Real.exp_bound_div_one_sub_of_interval (x := 1/2) (by norm_num) (by norm_num)
  have he := (Real.exp_le_exp.mpr (show α*(1/8+0) ≤ 1/2 by linarith)).trans h
  linarith

-- Bound each scalar channel after bounding R between I and 3I.
private theorem channel (α x v : ℝ) (hb : α ≤ 1/4) :
    2*x*(α*x + (-x+v/4)) + 3/16*(-x+v/4)^2 - v^2 ≤ -(x^2+v^2)/4 := by
  nlinarith only [mul_nonneg (sub_nonneg.mpr hb) (sq_nonneg x),
    sq_nonneg (x-v), sq_nonneg x, sq_nonneg v]

/-- Strict feasibility, with no trajectory or integral hypotheses. -/
theorem feasible {α : ℝ} (hb : α ≤ 1/4) : (-lmi (-1) D 1 R γ α).PosDef := by
  have hs : (1 : Mat n).IsSymm := Matrix.isSymm_one
  apply PosDef.of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.mpr (lmi_symm _ _ _ _ _ _ hs symmR).neg)
  intro z hz
  let X : Vec n := z ∘ Sum.inl
  let v : Vec n := z ∘ Sum.inr
  have en : 0 < (X ⟨0,0⟩^2 + X ⟨0,1⟩^2) + (v ⟨0,0⟩^2 + v ⟨0,1⟩^2) := by
    simpa [X, v, Fintype.sum_sum_type, Fintype.sum_sigma, Fin.sum_univ_two] using energy_pos z hz
  suffices h : quad (lmi (-1) D 1 R γ α) (Sum.elim X v) < 0 by
    have he : Sum.elim X v = z := Sum.elim_comp_inl_inr z
    simpa [he, quad, neg_mulVec, dotProduct_neg] using h
  rw [lmi_quad _ _ _ _ _ _ hs]
  simp [flowV, gquad, bquad, quad, D, γ, R, neg_mulVec, smul_mulVec, one_mulVec,
    dotProduct, mulVec, Fintype.sum_sigma, Fin.sum_univ_two]
  nlinarith only [en, channel α (X ⟨0,0⟩) (v ⟨0,0⟩) hb, channel α (X ⟨0,1⟩) (v ⟨0,1⟩) hb,
    sq_nonneg ((-X ⟨0,0⟩ + v ⟨0,0⟩/4) - (-X ⟨0,1⟩ + v ⟨0,1⟩/4)), sq_nonneg (v ⟨0,0⟩ + v ⟨0,1⟩)]

/-- At positive rate the top-left diagonal entry detects shifting the output row by mistake. -/
theorem reject_shifted_row :
    let F := (-1 : Mat n) + (1/4 : ℝ) • (1 : Mat n)
    let Y := fromCols F D
    let S := blockDiagonal' (fun i => (γ i ^ 2) • R i)
    lmi (-1) D 1 R γ (1/4) ≠ fromBlocks (Fᵀ + F) D Dᵀ (-blockDiagonal' R) + Yᵀ*S*Y := by
  dsimp only
  intro h
  have he := congrArg (fun M : Matrix (Idx n ⊕ Idx n) (Idx n ⊕ Idx n) ℝ => M (.inl ⟨0,0⟩) (.inl ⟨0,0⟩)) h
  norm_num [lmi, Matrix.mul_apply, Fintype.sum_sigma, Fin.sum_univ_two, γ, R, Matrix.one_apply] at he

/-- The physical conclusion quantifies over independent initial state and held vectors. -/
def UniformAt (ρ : ℝ) : Prop := ∃ L > (0:ℝ), ∀ S : Sched budget, Legal budget S → ∀ x0 u : Vec n,
  (∃ x, PlantSol A D S x0 u x ∧ ∀ y, PlantSol A D S x0 u y → EqOn y x (Ici 0)) ∧
  (∀ x, PlantSol A D S x0 u x → ∀ t, 0 ≤ t →
    euc (x t) ≤ L * Real.exp (-ρ*t) * max (euc x0) (euc u))

private theorem certified {α : ℝ} (ha : 0 ≤ α) (hb : α ≤ 1/4) :
    ∃ ρ > (0:ℝ), (0 < α → ρ = α) ∧ UniformAt ρ := by
  have cert := (corollaryFour budget A 1 (1 : Mat n) D R PosDef.one weight_pd).1
  simp only [Matrix.one_mul, A, sub_add_cancel] at cert
  exact cert α ha γ (radius_le ha hb) (feasible hb)

/-- The age certificate is feasible here, and the second clause retains exactly P and R. -/
theorem exact_zero_radius : (-lmi (-1) D 1 R (radius budget 0 le_rfl) 0).PosDef := by
  have keep := (corollaryFour budget A 1 (1 : Mat n) D R PosDef.one weight_pd).2
  simp only [Matrix.one_mul, A, sub_add_cancel] at keep
  apply keep
  exact lmi_mono _ _ _ R _ γ 0 PosDef.one weight_pd (by intro; norm_num [budget])
    (by intro; norm_num [budget, γ]) (feasible (by norm_num))

theorem zero_rate_test : ∃ ρ > (0:ℝ), UniformAt ρ := by
  obtain ⟨ρ,hρ,_,h⟩ := certified (α := 0) le_rfl (by norm_num)
  exact ⟨ρ,hρ,h⟩

theorem prescribed_rate_test : UniformAt (1/4) := by
  obtain ⟨ρ,_,hρ,h⟩ := certified (α := 1/4) (by norm_num) le_rfl
  exact hρ (by norm_num) ▸ h

end JFID.CL.ClosedTests
