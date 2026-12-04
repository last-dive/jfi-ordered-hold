import Named.Feedback

open Set Matrix
noncomputable section
namespace JFID.CL

/-- The manuscript value H = max_i (h_i+d_i), for any nonempty family. -/
def paperBudget {m : ℕ} (hm : 0 < m) (l h δ d : Fin m → ℝ)
    (hl : ∀ i, 0<l i) (lh : ∀ i, l i ≤ h i) (hδ : ∀ i, 0≤δ i) (δd : ∀ i, δ i ≤ d i) : Budget m where
  h := h
  d := d
  l := l
  δ := δ
  H := Finset.univ.sup' ⟨⟨0,hm⟩, Finset.mem_univ _⟩ (fun i => h i+d i)
  hl := hl
  lh := lh
  hδ := hδ
  δd := δd
  startup i := Finset.le_sup' (fun j => h j+d j) (Finset.mem_univ i)

theorem uniform_legal {m : ℕ} (b : Budget m) :
    Legal b (fun i => JFI.uniform (b.h i) (b.d i) (b.hh i) (b.hd i)) := fun i =>
  JFI.uniform_original (b.hh i) (b.hd i) (b.lh i) (b.δd i) (b.startup i)

/-- The radius used in (15) is exactly the greatest induced norm in (3),
including the shared first-application deadline and both local lower bounds. -/
theorem radius_greatest {m : ℕ} (b : Budget m) (i : Fin m) {α : ℝ} (ha : 0 ≤ α) :
    IsGreatest ((fun S => ‖JFIWeighted.weightedHalfLink (b.hh i) (b.hd i) ha S‖) ''
      {S : JFI.Schedule (b.h i) (b.d i) | JFI.Original (b.l i) (b.δ i) b.H S}) (radius b α ha i) :=
  (JFIWeighted.phaseB (b.hl i) (b.lh i) (b.hδ i) (b.δd i) (b.startup i) ha).2.2

/-- In the coordinate encoding the norm in the state conclusion is genuinely Euclidean. -/
theorem euc_eq_norm {m : ℕ} {n : Fin m → ℕ} (v : Vec n) :
    euc v = ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Idx n))‖ := by
  apply (sq_eq_sq₀ (euc_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.real_norm_sq_eq, euc, Real.sq_sqrt (by positivity)]

end JFID.CL
