import Named.Hold
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

noncomputable section
open Set MeasureTheory Filter Matrix
open scoped Topology Matrix
namespace JFID.CL

variable {m : ℕ} {n : Fin m → ℕ} {B : Budget m}

/-- With `C = A + D`, the error-input form of the RHS is the paper's plant
with held input. Its startup and active coordinates are `hold_before` and `hold_active`. -/
theorem rhs_eq_plant (A D : Mat n) (S : Sched B) (u : Vec n) (x : ℝ → Vec n) (t : ℝ) :
    rhs (A + D) D S u x t = A *ᵥ x t + D *ᵥ hold S u x t := by
  rw [rhs, add_mulVec, mulVec_sub]
  abel

/-- Carathéodory solution on the nonnegative half-line. The initial state and
initial held input are independent, and negative times are unconstrained. -/
def Phys (C D : Mat n) (S : Sched B) (x0 u : Vec n) (x : ℝ → Vec n) : Prop :=
  x 0 = x0 ∧ (∀ T : ℝ, 0 ≤ T → ∀ j : Idx n,
    AbsolutelyContinuousOnInterval (fun t => x t j) 0 T) ∧
  ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), HasDerivAt x (rhs C D S u x t) t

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

private theorem projection_ac (C D : Mat n) (S : Sched B) (x0 u : Vec n) (x : ℝ → Vec n)
    (sol : Sol C D S x0 u x) (L : Vec n →L[ℝ] ℝ) {T : ℝ} (hT : 0 ≤ T) :
    AbsolutelyContinuousOnInterval (fun t => L (x t)) 0 T := by
  have hi {v : ℝ} (hv : 0 ≤ v) := rhs_integrable_on C D S u x hv (sol.1.mono Icc_subset_Ici_self)
  have hp : IntervalIntegrable (fun t => L (rhs C D S u x t)) volume 0 T :=
    ⟨L.integrable_comp (hi hT).1, L.integrable_comp (hi hT).2⟩
  have hc : ContDiff ℝ 1 (fun _ : ℝ => L x0) := contDiff_const
  apply ac_congr_on (hc.contDiffOn.absolutelyContinuousOnInterval.fun_add
    (hp.absolutelyContinuousOnInterval_intervalIntegral (c := 0) (by simp)))
  intro t ht
  rw [uIcc_of_le hT] at ht
  dsimp only
  rw [L.intervalIntegral_comp_comm (hi ht.1), sol.2 t ht.1, map_add]

private theorem projection_displacement (L : Vec n →L[ℝ] ℝ) (x F : ℝ → Vec n) {T : ℝ}
    (hT : 0 ≤ T) (hi : IntervalIntegrable F volume 0 T)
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

/-- The physical ODE and the integral equation describe exactly the same paths. -/
theorem physical_iff (C D : Mat n) (S : Sched B) (x0 u : Vec n) (x : ℝ → Vec n) :
    Phys C D S x0 u x ↔ Sol C D S x0 u x := by
  constructor
  · rintro ⟨hx0, hac, hd⟩
    rw [ae_restrict_iff' measurableSet_Ioi] at hd
    have c (T : ℝ) (hT : 0 ≤ T) : ContinuousOn x (Icc 0 T) := by
      apply continuousOn_pi.mpr
      intro j
      simpa only [uIcc_of_le hT] using (hac T hT j).continuousOn
    constructor
    · intro t ht
      change 0 ≤ t at ht
      have hl : t < t + 1 := by linarith
      rw [← continuousWithinAt_inter (Iic_mem_nhds hl), Ici_inter_Iic]
      exact c (t+1) (ht.trans hl.le) t ⟨ht, hl.le⟩
    · intro T hT
      have hi := rhs_integrable_on C D S u x hT (c T hT)
      rw [← hx0]
      funext j
      exact projection_displacement (ContinuousLinearMap.proj j) x _ hT hi (hac T hT j) hd
  · intro sol
    refine ⟨by simpa using sol.2 0 le_rfl, fun T hT j =>
      projection_ac C D S x0 u x sol (ContinuousLinearMap.proj j) hT, ?_⟩
    rw [ae_restrict_iff' measurableSet_Ioi]
    have hi (n : ℕ) := (rhs_integrable_on C D S u x (T := (n : ℝ)) (Nat.cast_nonneg n)
      (sol.1.mono Icc_subset_Ici_self)).ae_hasDerivAt_integral
    filter_upwards [ae_all_iff.mpr hi] with t ht hpos
    obtain ⟨n, hn⟩ := exists_nat_ge t
    have hm : t ∈ uIcc 0 (n : ℝ) := by rw [uIcc_of_le (Nat.cast_nonneg n)]; exact ⟨hpos.le, hn⟩
    apply ((ht n hm 0 (by simp)).const_add x0).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hpos] with v hv using sol.2 v hv.le

end JFID.CL
