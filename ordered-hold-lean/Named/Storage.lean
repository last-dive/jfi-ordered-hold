import Named.StorageCore
import Named.Hold

noncomputable section
open Set MeasureTheory Filter Matrix
open scoped Matrix
namespace JFID.CL
variable {m : ℕ} {n : Fin m → ℕ} {B : Budget m}

/-- Exact storage identity, including horizons that end at a switch. Local integrability
comes from the selector and continuity, and the product rule is used only a.e. -/
theorem storage_balance (C D P : Mat n) (hP : P.PosDef) (α : ℝ) (S : Sched B) (x0 u : Vec n)
    (x : ℝ → Vec n) (hs : Sol C D S x0 u x) {T : ℝ} (hT : 0 ≤ T) :
    quad P (Xw α x T) - quad P x0 = ∫ t in 0..T, flowV P α (Xw α x t) (Yw α C D S u x t) := by
  obtain ⟨V, hV, ac, dV⟩ := storage_ac C D P (isHermitian_iff_isSymm.mp hP.isHermitian).eq
    α S x0 u x hs (fun _ ht => rhs_integrable_on C D S u x ht (hs.1.mono Icc_subset_Ici_self)) hT
  have e0 : Xw α x 0 = x0 := by simp [Xw, hs.2 0 le_rfl]
  rw [← e0, ← hV T hT, ← hV 0 le_rfl, ← ac.integral_deriv_eq_sub]
  apply intervalIntegral.integral_congr_ae
  filter_upwards [dV] with t ht hm
  exact (ht (uIoc_subset_uIcc hm)).deriv

/-- On any measure, a fixed finite matrix pairs two square-integrable scalar arrays
into an integrable scalar function. Includes `quad` on any of the weighted signals. -/
theorem storage_bilin_integrable {ι κ : Type*} [Fintype ι] [Fintype κ] {μ : Measure ℝ}
    (A : Matrix ι κ ℝ) {f : ℝ → ι → ℝ} {g : ℝ → κ → ℝ}
    (hf : ∀ i, MemLp (fun t => f t i) 2 μ) (hg : ∀ j, MemLp (fun t => g t j) 2 μ) :
    Integrable (fun t => f t ⬝ᵥ A *ᵥ g t) μ := by
  apply integrable_finsetSum
  intro i _
  apply (hf i).integrable_mul (q := 2)
  exact memLp_finsetSum Finset.univ fun j _ => (hg j).const_mul (A i j)

theorem quad_intervalIntegrable {ι : Type*} [Fintype ι] (P : Matrix ι ι ℝ) (f : ℝ → ι → ℝ)
    {T : ℝ} (hT : 0 ≤ T) (hf : ∀ i, MemLp (fun t => f t i) 2 (volume.restrict (Icc 0 T))) :
    IntervalIntegrable (fun t => quad P (f t)) volume 0 T :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le hT).2 (storage_bilin_integrable P hf hf)

theorem flowV_integrable_on (C D P : Mat n) (α : ℝ) (S : Sched B) (u : Vec n) (x : ℝ → Vec n)
    {T : ℝ} (hT : 0 ≤ T) (hc : ContinuousOn x (Icc 0 T)) :
    IntervalIntegrable (fun t => flowV P α (Xw α x t) (Yw α C D S u x t)) volume 0 T := by
  apply (intervalIntegrable_iff_integrableOn_Icc_of_le hT).2
  have hx := Xw_memLp_on α x hc 2
  have hy := Yw_memLp_on α C D S u x hc 2
  apply Integrable.const_mul
  exact storage_bilin_integrable P (fun i => hx.eval i)
    (fun i => ((hx.eval i).const_mul α).add (hy.eval i))

end JFID.CL
