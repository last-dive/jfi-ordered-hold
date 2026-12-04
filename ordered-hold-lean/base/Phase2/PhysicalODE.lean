import Phase2.Regular
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

open Set MeasureTheory Filter
open scoped Topology
noncomputable section
namespace JFI180

/-- Carathéodory solution of the original plant with packet holding and the two
prescribed startup inputs. Nothing is required of the path at negative times. -/
def PhysicalSolution (S : Timing) (x0 u : State) (x : Path) : Prop :=
  x 0 = x0 ∧ (∀ T : ℝ, 0 ≤ T →
    AbsolutelyContinuousOnInterval (fun t => (x t).1) 0 T ∧
    AbsolutelyContinuousOnInterval (fun t => (x t).2) 0 T) ∧
  ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), HasDerivAt x (plant (x t) (heldPair S u x t)) t

private theorem ac_congr_on {f g : ℝ → ℝ} {a b : ℝ}
    (hf : AbsolutelyContinuousOnInterval f a b) (he : EqOn f g (uIcc a b)) :
    AbsolutelyContinuousOnInterval g a b := by
  rw [absolutelyContinuousOnInterval_iff] at hf ⊢
  intro ε hε
  obtain ⟨δ, hδ, hh⟩ := hf ε hε
  refine ⟨δ, hδ, fun E hE hlen => ?_⟩
  convert hh E hE hlen using 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [he (hE.1 i hi).1, he (hE.1 i hi).2]

private theorem projection_ac (S : Timing) (x0 u : State) (x : Path) (sol : Solution S x0 u x)
    (L : State →L[ℝ] ℝ) {T : ℝ} (hT : 0 ≤ T) :
    AbsolutelyContinuousOnInterval (fun t => L (x t)) 0 T := by
  have hi := rhs_integrable_on S u x hT (sol.1.mono Icc_subset_Ici_self)
  have hp : IntervalIntegrable (fun t => L (rhs S u x t)) volume 0 T :=
    ⟨L.integrable_comp hi.1, L.integrable_comp hi.2⟩
  have hc : ContDiff ℝ 1 (fun _ : ℝ => L x0) := contDiff_const
  apply ac_congr_on (hc.contDiffOn.absolutelyContinuousOnInterval.fun_add
    (hp.absolutelyContinuousOnInterval_intervalIntegral (c := 0) (by simp)))
  intro t ht
  rw [uIcc_of_le hT] at ht
  dsimp only
  rw [L.intervalIntegral_comp_comm (rhs_integrable_on S u x ht.1 (sol.1.mono Icc_subset_Ici_self)),
    sol.2 t ht.1, map_add]

private theorem projection_displacement (L : State →L[ℝ] ℝ) (x F : Path) {T : ℝ} (hT : 0 ≤ T)
    (hi : IntervalIntegrable F volume 0 T)
    (hac : AbsolutelyContinuousOnInterval (fun t => L (x t)) 0 T)
    (hd : ∀ᵐ t, t ∈ Ioi (0 : ℝ) → HasDerivAt x (F t) t) :
    L (x T) = L (x 0 + ∫ t in 0..T, F t) := by
  rw [map_add, ← L.intervalIntegral_comp_comm hi]
  have he : (∫ t in 0..T, deriv (fun v => L (x v)) t) = ∫ t in 0..T, L (F t) := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hd] with t ht hmem
    rw [uIoc_of_le hT] at hmem
    exact (L.hasFDerivAt.comp_hasDerivAt t (ht hmem.1)).deriv
  rw [hac.integral_deriv_eq_sub] at he
  linarith

/-- The integral equation and the a.e. plant ODE characterize exactly the same paths,
including startup and arbitrary behavior before time zero. -/
theorem physical_iff (S : Timing) (x0 u : State) (x : Path) :
    PhysicalSolution S x0 u x ↔ Solution S x0 u x := by
  constructor
  · rintro ⟨hx0, hac, hd⟩
    rw [ae_restrict_iff' measurableSet_Ioi] at hd
    have c (T : ℝ) (hT : 0 ≤ T) : ContinuousOn x (Icc 0 T) := by
      obtain ⟨a, b⟩ := hac T hT
      simpa only [uIcc_of_le hT] using a.continuousOn.prodMk b.continuousOn
    constructor
    · intro t ht
      change 0 ≤ t at ht
      have hl : t < t + 1 := by linarith
      rw [← continuousWithinAt_inter (Iic_mem_nhds hl), Ici_inter_Iic]
      exact c (t+1) (ht.trans hl.le) t ⟨ht, hl.le⟩
    · intro T hT
      have hi := rhs_integrable_on S u x hT (c T hT)
      obtain ⟨a, b⟩ := hac T hT
      rw [← hx0]
      exact Prod.ext (projection_displacement (ContinuousLinearMap.fst ℝ ℝ ℝ) x _ hT hi a hd)
        (projection_displacement (ContinuousLinearMap.snd ℝ ℝ ℝ) x _ hT hi b hd)
  · intro sol
    refine ⟨by simpa using sol.2 0 le_rfl, fun T hT =>
      ⟨projection_ac S x0 u x sol (ContinuousLinearMap.fst ℝ ℝ ℝ) hT,
       projection_ac S x0 u x sol (ContinuousLinearMap.snd ℝ ℝ ℝ) hT⟩, ?_⟩
    rw [ae_restrict_iff' measurableSet_Ioi]
    have hi (n : ℕ) := (rhs_integrable_on S u x (T := (n:ℝ)) (Nat.cast_nonneg n)
      (sol.1.mono Icc_subset_Ici_self)).ae_hasDerivAt_integral
    filter_upwards [ae_all_iff.mpr hi] with t ht hpos
    obtain ⟨n, hn⟩ := exists_nat_ge t
    have hm : t ∈ uIcc 0 (n : ℝ) := by rw [uIcc_of_le (Nat.cast_nonneg n)]; exact ⟨hpos.le, hn⟩
    apply ((ht n hm 0 (by simp)).const_add x0).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hpos] with v hv using sol.2 v hv.le

end JFI180
