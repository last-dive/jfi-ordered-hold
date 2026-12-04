import Named.ClosedModel
import Phase2.Regular
import Mathlib.MeasureTheory.SpecificCodomains.Pi

noncomputable section
open Set MeasureTheory Matrix
open scoped Matrix ENNReal
namespace JFID.CL

variable {m : ℕ} {n : Fin m → ℕ} {B : Budget m}

/-- Each coordinate is exactly the scalar last-applied-packet selector.
The scalar results use the disjoint `Ico` holding intervals, so empty intervals
at a tie never require a choice of convention. -/
theorem hold_coord (S : Sched B) (u : Vec n) (x : ℝ → Vec n) (j : Idx n) :
    (fun t => hold S u x t j) = JFI180.held (S j.1) (u j) (fun t => x t j) := rfl

theorem hold_before (S : Sched B) (u : Vec n) (x : ℝ → Vec n) (j : Idx n)
    {t : ℝ} (ht : t < (S j.1).a 0) : hold S u x t j = u j :=
  JFI180.held_before (S j.1) (u j) (fun s => x s j) ht

theorem hold_active (S : Sched B) (u : Vec n) (x : ℝ → Vec n) (j : Idx n)
    {k : ℕ} {t : ℝ} (ht : t ∈ Ico ((S j.1).a k) ((S j.1).a (k+1))) :
    hold S u x t j = x ((S j.1).s k) j :=
  JFI180.held_active (S j.1) (u j) (fun s => x s j) ht

theorem hold_measurable (S : Sched B) (u : Vec n) (x : ℝ → Vec n) : Measurable (hold S u x) :=
  measurable_pi_iff.mpr fun j => JFI180.held_measurable (S j.1) (u j) (fun s => x s j)

theorem hold_norm_le (S : Sched B) (u : Vec n) (x : ℝ → Vec n) (j : Idx n)
    {T t K : ℝ} (ht : t ≤ T) (hb : ∀ s ∈ Icc 0 T, ‖x s j‖ ≤ K) :
    ‖hold S u x t j‖ ≤ max ‖u j‖ K :=
  JFI180.held_norm_le (S j.1) (u j) (fun s => x s j) ht hb

theorem hold_vec_norm_le (S : Sched B) (u : Vec n) (x : ℝ → Vec n)
    {T t K : ℝ} (ht : t ≤ T) (hb : ∀ s ∈ Icc 0 T, ‖x s‖ ≤ K) :
    ‖hold S u x t‖ ≤ max ‖u‖ K := by
  apply (pi_norm_le_iff_of_nonneg ((norm_nonneg u).trans (le_max_left ..))).mpr
  exact fun j => (hold_norm_le S u x j ht (fun s hs => (norm_le_pi_norm _ _).trans (hb s hs))).trans
    (max_le_max_right K (norm_le_pi_norm _ _))

theorem hold_causal (S : Sched B) (u : Vec n) {x y : ℝ → Vec n} {t : ℝ}
    (he : EqOn x y (Icc 0 t)) : hold S u x t = hold S u y t := by
  funext j
  exact JFI180.held_causal (S j.1) (u j) (fun s hs => congrFun (he hs) j)

theorem rhs_eqOn (C D : Mat n) (S : Sched B) (u : Vec n) {x y : ℝ → Vec n} {T : ℝ}
    (he : EqOn x y (Icc 0 T)) : EqOn (rhs C D S u x) (rhs C D S u y) (Icc 0 T) := by
  intro t ht
  simp only [rhs, he ht, hold_causal S u (he.mono (Icc_subset_Icc_right ht.2))]

theorem hold_memLp_on (S : Sched B) (u : Vec n) (x : ℝ → Vec n) {T : ℝ}
    (hc : ContinuousOn x (Icc 0 T)) (p : ℝ≥0∞) : MemLp (hold S u x) p (volume.restrict (Icc 0 T)) :=
  MemLp.of_eval fun j => JFI180.held_memLp_on (S j.1) (u j) (fun s => x s j)
    ((continuous_apply j).comp_continuousOn hc) p

/-- Multiplication by a fixed matrix preserves all exponents, even on an arbitrary measure. -/
theorem memLp_mulVec {μ : Measure ℝ} {p : ℝ≥0∞} (M : Mat n) {f : ℝ → Vec n}
    (hf : MemLp f p μ) : MemLp (fun t => M *ᵥ f t) p μ := by
  apply MemLp.of_eval
  intro j
  exact memLp_finsetSum Finset.univ fun k _ => (hf.eval k).const_mul (M j k)

theorem rhs_memLp_on (C D : Mat n) (S : Sched B) (u : Vec n) (x : ℝ → Vec n) {T : ℝ}
    (hc : ContinuousOn x (Icc 0 T)) (p : ℝ≥0∞) : MemLp (rhs C D S u x) p (volume.restrict (Icc 0 T)) := by
  have hx := JFI180.memLp_on_of_continuousOn hc p
  exact (memLp_mulVec C hx).add (memLp_mulVec D ((hold_memLp_on S u x hc p).sub hx))

theorem rhs_integrable_on (C D : Mat n) (S : Sched B) (u : Vec n) (x : ℝ → Vec n) {T : ℝ}
    (hT : 0 ≤ T) (hc : ContinuousOn x (Icc 0 T)) : IntervalIntegrable (rhs C D S u x) volume 0 T :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr
    (memLp_one_iff_integrable.mp (rhs_memLp_on C D S u x hc 1))

theorem weight_memLp_on (α T : ℝ) (p : ℝ≥0∞) :
    MemLp (fun t => Real.exp (α * t)) p (volume.restrict (Icc 0 T)) :=
  JFI180.memLp_on_of_continuousOn (show Continuous (fun t => Real.exp (α * t)) by fun_prop).continuousOn p

theorem Xw_memLp_on (α : ℝ) (x : ℝ → Vec n) {T : ℝ} (hc : ContinuousOn x (Icc 0 T)) (p : ℝ≥0∞) :
    MemLp (Xw α x) p (volume.restrict (Icc 0 T)) :=
  (JFI180.memLp_on_of_continuousOn hc p).smul (weight_memLp_on α T ⊤)

theorem Yw_memLp_on (α : ℝ) (C D : Mat n) (S : Sched B) (u : Vec n) (x : ℝ → Vec n) {T : ℝ}
    (hc : ContinuousOn x (Icc 0 T)) (p : ℝ≥0∞) : MemLp (Yw α C D S u x) p (volume.restrict (Icc 0 T)) :=
  (rhs_memLp_on C D S u x hc p).smul (weight_memLp_on α T ⊤)

theorem Vw_memLp_on (α : ℝ) (S : Sched B) (u : Vec n) (x : ℝ → Vec n) {T : ℝ}
    (hc : ContinuousOn x (Icc 0 T)) (p : ℝ≥0∞) : MemLp (Vw α S u x) p (volume.restrict (Icc 0 T)) :=
  ((hold_memLp_on S u x hc p).sub (JFI180.memLp_on_of_continuousOn hc p)).smul (weight_memLp_on α T ⊤)

theorem start_memLp_on (α : ℝ) (S : Sched B) (u : Vec n) (x : ℝ → Vec n) {T : ℝ}
    (hc : ContinuousOn x (Icc 0 T)) (p : ℝ≥0∞) : MemLp (startVec α S u x) p (volume.restrict (Icc 0 T)) := by
  apply MemLp.of_eval
  intro j
  have hx := (JFI180.memLp_on_of_continuousOn hc p).eval j
  exact MemLp.indicator (measurableSet_Iio (a := (S j.1).a 0))
    (((memLp_const (u j)).sub hx).smul (weight_memLp_on α T ⊤))

theorem loc_rhs (C D : Mat n) (S : Sched B) (u : Vec n) (x : ℝ → Vec n)
    (hc : ContinuousOn x (Ici 0)) (j : Idx n) : JFI180.Loc2 (fun t => rhs C D S u x t j) :=
  fun _ _ => (rhs_memLp_on C D S u x (hc.mono Icc_subset_Ici_self) 2).eval j

theorem loc_hold (S : Sched B) (u : Vec n) (x : ℝ → Vec n)
    (hc : ContinuousOn x (Ici 0)) (j : Idx n) : JFI180.Loc2 (fun t => hold S u x t j) :=
  fun _ _ => (hold_memLp_on S u x (hc.mono Icc_subset_Ici_self) 2).eval j

theorem loc_Xw (α : ℝ) (x : ℝ → Vec n) (hc : ContinuousOn x (Ici 0)) (j : Idx n) :
    JFI180.Loc2 (fun t => Xw α x t j) :=
  fun _ _ => (Xw_memLp_on α x (hc.mono Icc_subset_Ici_self) 2).eval j

theorem loc_Yw (α : ℝ) (C D : Mat n) (S : Sched B) (u : Vec n) (x : ℝ → Vec n)
    (hc : ContinuousOn x (Ici 0)) (j : Idx n) : JFI180.Loc2 (fun t => Yw α C D S u x t j) :=
  fun _ _ => (Yw_memLp_on α C D S u x (hc.mono Icc_subset_Ici_self) 2).eval j

theorem loc_Vw (α : ℝ) (S : Sched B) (u : Vec n) (x : ℝ → Vec n)
    (hc : ContinuousOn x (Ici 0)) (j : Idx n) : JFI180.Loc2 (fun t => Vw α S u x t j) :=
  fun _ _ => (Vw_memLp_on α S u x (hc.mono Icc_subset_Ici_self) 2).eval j

theorem loc_start (α : ℝ) (S : Sched B) (u : Vec n) (x : ℝ → Vec n)
    (hc : ContinuousOn x (Ici 0)) (j : Idx n) : JFI180.Loc2 (fun t => startVec α S u x t j) :=
  fun _ _ => (start_memLp_on α S u x (hc.mono Icc_subset_Ici_self) 2).eval j

end JFID.CL
