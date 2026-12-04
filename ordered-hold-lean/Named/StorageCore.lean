import Named.ClosedModel
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

noncomputable section
open Set MeasureTheory Filter Matrix
open scoped Matrix
namespace JFID.CL
variable {m : ℕ} {n : Fin m → ℕ} {B : Budget m}

/-- The weighted physical velocity is the closed-loop expression in weighted coordinates. -/
theorem Yw_eq (α : ℝ) (C D : Mat n) (S : Sched B) (u : Vec n) (x : ℝ → Vec n) (t : ℝ) :
    Yw α C D S u x t = C *ᵥ Xw α x t + D *ᵥ Vw α S u x t := by
  simp only [Xw, Yw, Vw, rhs, mulVec_smul, smul_add]

/-- Extend each weighted projection via the integral equation, rather than differentiating
an arbitrary continuation of the physical trajectory to negative time. -/
theorem storage_projected_flow (C D : Mat n) (α : ℝ) (S : Sched B) (x0 u : Vec n)
    (x : ℝ → Vec n) (hs : Sol C D S x0 u x)
    (hI : ∀ t, 0 ≤ t → IntervalIntegrable (rhs C D S u x) volume 0 t)
    (L : Vec n →L[ℝ] ℝ) {T : ℝ} (hT : 0 ≤ T) :
    ∃ z : ℝ → ℝ, (∀ t, 0 ≤ t → z t = L (Xw α x t)) ∧ AbsolutelyContinuousOnInterval z 0 T ∧
      ∀ᵐ t, t ∈ uIcc 0 T → HasDerivAt z (L (α • Xw α x t + Yw α C D S u x t)) t := by
  let f := fun t => L (rhs C D S u x t)
  let p := fun t => L x0 + ∫ v in 0..t, f v
  have hp (t : ℝ) (ht : 0 ≤ t) : p t = L (x t) := by
    dsimp [p, f]
    rw [L.intervalIntegral_comp_comm (hI t ht), hs.2 t ht, map_add]
  have hf : IntervalIntegrable f volume 0 T :=
    ⟨L.integrable_comp (hI T hT).1, L.integrable_comp (hI T hT).2⟩
  have hw : ContDiff ℝ 1 (fun t : ℝ => Real.exp (α*t)) := by fun_prop
  have hc : ContDiff ℝ 1 (fun _ : ℝ => L x0) := contDiff_const
  have hac : AbsolutelyContinuousOnInterval p 0 T :=
    hc.contDiffOn.absolutelyContinuousOnInterval.fun_add
      (hf.absolutelyContinuousOnInterval_intervalIntegral (c := 0) (by simp))
  refine ⟨fun t => Real.exp (α*t) * p t, ?_, hw.contDiffOn.absolutelyContinuousOnInterval.fun_mul hac, ?_⟩
  · intro t ht
    simp [hp t ht, Xw]
  · filter_upwards [hf.ae_hasDerivAt_integral] with t ht
    intro hm
    have h0 : 0 ≤ t := ((uIcc_of_le hT) ▸ hm : t ∈ Icc 0 T).1
    have dw : HasDerivAt (fun v : ℝ => Real.exp (α*v)) (Real.exp (α*t)*α) t := by
      simpa using ((hasDerivAt_id t).const_mul α).exp
    have dp : HasDerivAt p (f t) t := (ht hm 0 (by simp)).const_add _
    apply (dw.mul dp).congr_deriv
    simp [hp t h0, Xw, Yw, f, smul_eq_mul]
    ring

private theorem ac_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) {a b : ℝ}
    (hf : ∀ i, AbsolutelyContinuousOnInterval (f i) a b) :
    AbsolutelyContinuousOnInterval (fun t => ∑ i ∈ s, f i t) a b := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact (contDiff_const (c := (0 : ℝ)) (n := 1) (𝕜 := ℝ)).contDiffOn.absolutelyContinuousOnInterval
  | insert i s hi ih =>
    simpa only [Finset.sum_insert hi] using (hf i).fun_add ih

/-- A physical integral solution has a scalar AC storage representative whose derivative
is the claimed density a.e. Symmetry, but not positivity, is needed here. -/
theorem storage_ac (C D P : Mat n) (hP : Pᵀ = P) (α : ℝ) (S : Sched B) (x0 u : Vec n)
    (x : ℝ → Vec n) (hs : Sol C D S x0 u x)
    (hI : ∀ t, 0 ≤ t → IntervalIntegrable (rhs C D S u x) volume 0 t)
    {T : ℝ} (hT : 0 ≤ T) :
    ∃ V : ℝ → ℝ, (∀ t, 0 ≤ t → V t = quad P (Xw α x t)) ∧ AbsolutelyContinuousOnInterval V 0 T ∧
      ∀ᵐ t, t ∈ uIcc 0 T → HasDerivAt V (flowV P α (Xw α x t) (Yw α C D S u x t)) t := by
  classical
  let E (i : Idx n) : Vec n →L[ℝ] ℝ := ContinuousLinearMap.proj i
  let R (i : Idx n) : Vec n →L[ℝ] ℝ := ∑ j, P i j • E j
  have hR (i : Idx n) (v : Vec n) : R i v = (P *ᵥ v) i := by
    simp [R, E, mulVec, dotProduct, smul_eq_mul]
  choose p hp ap dp using fun i => storage_projected_flow C D α S x0 u x hs hI (E i) hT
  choose q hq aq dq using fun i => storage_projected_flow C D α S x0 u x hs hI (R i) hT
  let V := fun t => ∑ i, p i t * q i t
  refine ⟨V, ?_, ac_sum Finset.univ _ (fun i => (ap i).fun_mul (aq i)), ?_⟩
  · intro t ht
    simp [V, hp _ t ht, hq _ t ht, quad, dotProduct, hR, E]
  · filter_upwards [ae_all_iff.mpr dp, ae_all_iff.mpr dq] with t dt et
    intro ht
    have h0 : 0 ≤ t := ((uIcc_of_le hT) ▸ ht : t ∈ Icc 0 T).1
    let X := Xw α x t
    let K := α • X + Yw α C D S u x t
    have hd := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => (dt i ht).mul (et i ht))
    apply hd.congr_deriv
    change (∑ i, (E i K * q i t + p i t * R i K)) = 2 * (X ⬝ᵥ P *ᵥ K)
    simp only [Finset.sum_add_distrib, hp _ t h0, hq _ t h0, hR]
    change K ⬝ᵥ P *ᵥ X + X ⬝ᵥ P *ᵥ K = 2 * (X ⬝ᵥ P *ᵥ K)
    have e := dotProduct_transpose_mulVec P K X
    rw [hP] at e
    rw [e, two_mul]

end JFID.CL
