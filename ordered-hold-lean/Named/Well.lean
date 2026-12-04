import Named.ClosedModel
import Named.Hold
import Named.WellFixed
import Named.WellBounds

open Set MeasureTheory Filter
noncomputable section
namespace JFID.CL
variable {m : ℕ} {n : Fin m → ℕ} {B : Budget m}

/-- Local version of `Sol`: no condition on the path outside the horizon. -/
def SolOn (C D : Mat n) (S : Sched B) (x0 u : Vec n) (T : ℝ) (x : ℝ → Vec n) : Prop :=
  ContinuousOn x (Icc 0 T) ∧ ∀ t ∈ Icc 0 T, x t = x0 + ∫ v in 0..t, rhs C D S u x v

theorem SolOn.restrict {C D : Mat n} {S : Sched B} {x0 u : Vec n} {x : ℝ → Vec n} {T U : ℝ}
    (hx : SolOn C D S x0 u U x) (hTU : T ≤ U) : SolOn C D S x0 u T x :=
  ⟨hx.1.mono (Icc_subset_Icc_right hTU), fun t ht => hx.2 t ((Icc_subset_Icc_right hTU) ht)⟩

theorem Sol.restrict {C D : Mat n} {S : Sched B} {x0 u : Vec n} {x : ℝ → Vec n} {T : ℝ}
    (hx : Sol C D S x0 u x) : SolOn C D S x0 u T x :=
  ⟨hx.1.mono Icc_subset_Ici_self, fun t ht => hx.2 t ht.1⟩

theorem wellposed_on (C D : Mat n) (S : Sched B) (x0 u : Vec n) (T : ℝ) (hT : 0 ≤ T) :
    ∃ x, SolOn C D S x0 u T x ∧ ∀ y, SolOn C D S x0 u T y → EqOn y x (Icc 0 T) := by
  let k := fieldLip C D
  apply WellFixed.volterra_wellposed hT k (rhs C D S u) x0 (fun x _ => rhs_integrable_on C D S u x)
  · intro x y t b ht hb hist
    rw [mul_assoc]
    apply rhs_sub_norm_le C D S u x y ht (mul_nonneg (Real.exp_pos _).le hb)
    intro s hs
    apply (hist s hs).trans
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2
      (mul_nonneg (by norm_num) (fieldLip_nonneg C D)))) hb
  · exact fun h => rhs_eqOn C D S u h

/-- Every schedule admits a unique forward trajectory, with independently supplied
initial state and held inputs. The schedule's ordering/causality suffices: no
positive lower spacing, Hurwitz, energy, or compatibility hypothesis is used. -/
theorem wellposed (C D : Mat n) (S : Sched B) (x0 u : Vec n) :
    ∃ x, Sol C D S x0 u x ∧ ∀ y, Sol C D S x0 u y → EqOn y x (Ici 0) := by
  classical
  choose p sol uniq using wellposed_on C D S x0 u
  let x : ℝ → Vec n := fun t => if ht : 0 ≤ t then p t ht t else x0
  have same (T : ℝ) (hT : 0 ≤ T) : EqOn x (p T hT) (Icc 0 T) := by
    intro t ht
    have eq := uniq t ht.1 (p T hT) ((sol T hT).restrict ht.2)
    exact (dif_pos ht.1).trans (eq (right_mem_Icc.mpr ht.1)).symm
  have localSol (T : ℝ) (hT : 0 ≤ T) : SolOn C D S x0 u T x := by
    have he := same T hT
    refine ⟨(sol T hT).1.congr he, ?_⟩
    intro t ht
    rw [he ht, (sol T hT).2 t ht]
    congr 1
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le ht.1]
    exact (rhs_eqOn C D S u he.symm).mono (Icc_subset_Icc_right ht.2)
  refine ⟨x, ⟨?_, fun t ht => (localSol t ht).2 t (right_mem_Icc.mpr ht)⟩, ?_⟩
  · intro t ht
    have hlt : t < t + 1 := lt_add_one t
    have c := (localSol (t+1) (ht.trans hlt.le)).1 t ⟨ht, hlt.le⟩
    apply c.mono_of_mem_nhdsWithin
    exact inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds hlt))
  · intro y hy t ht
    have he := uniq t ht y hy.restrict
    exact (he (right_mem_Icc.mpr ht)).trans ((same t ht) (right_mem_Icc.mpr ht)).symm

end JFID.CL
