import JFI.Model
import JFI.Sharp

open Set MeasureTheory Filter
open scoped ENNReal
noncomputable section
namespace JFI

/-- Physical signals, identified modulo equality a.e. on the nonnegative half-line. -/
abbrev HalfL2 := Lp ℝ 2 (volume.restrict (Ici (0 : ℝ)))

private def restrictFn (f : SignalL2) : HalfL2 :=
  ((Lp.memLp f).restrict (Ici 0)).toLp f

private theorem restrictFn_ae (f : SignalL2) :
    ⇑(restrictFn f) =ᵐ[volume.restrict (Ici 0)] f := MemLp.coeFn_toLp _

private def restrictLinear : SignalL2 →ₗ[ℝ] HalfL2 where
  toFun := restrictFn
  map_add' f g := by
    apply Lp.ext
    exact ((restrictFn_ae _).trans (ae_restrict_of_ae (Lp.coeFn_add f g))).trans
      ((Lp.coeFn_add _ _).trans ((restrictFn_ae f).add (restrictFn_ae g))).symm
  map_smul' c f := by
    apply Lp.ext
    exact ((restrictFn_ae _).trans (ae_restrict_of_ae (Lp.coeFn_smul c f))).trans
      ((Lp.coeFn_smul c _).trans ((restrictFn_ae f).const_smul c)).symm

private theorem restrict_bound (f : SignalL2) : ‖restrictLinear f‖ ≤ ‖f‖ := by
  change ‖((Lp.memLp f).restrict (Ici 0)).toLp f‖ ≤ ‖f‖
  rw [Lp.norm_toLp, Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.memLp f).2.ne (eLpNorm_mono_measure f Measure.restrict_le_self)

/-- Restriction of whole-line signals to physical time. -/
def halfRestrict : SignalL2 →L[ℝ] HalfL2 :=
  restrictLinear.mkContinuous 1 (fun f => by simpa only [one_mul] using restrict_bound f)

theorem halfRestrict_ae (f : SignalL2) :
    ⇑(halfRestrict f) =ᵐ[volume.restrict (Ici 0)] f := restrictFn_ae f

theorem norm_halfRestrict_apply_le (f : SignalL2) : ‖halfRestrict f‖ ≤ ‖f‖ := restrict_bound f

private def extendFn (f : HalfL2) : SignalL2 :=
  ((memLp_indicator_iff_restrict measurableSet_Ici).2 (Lp.memLp f)).toLp ((Ici 0).indicator f)

private theorem extendFn_ae (f : HalfL2) :
    ⇑(extendFn f) =ᵐ[volume] (Ici 0).indicator f := MemLp.coeFn_toLp _

private def extendLinear : HalfL2 →ₗ[ℝ] SignalL2 where
  toFun := extendFn
  map_add' f g := by
    apply Lp.ext
    refine ((extendFn_ae _).trans ((ae_eq_restrict_iff_indicator_ae_eq measurableSet_Ici).mp
      (Lp.coeFn_add f g))).trans ?_
    rw [Set.indicator_add']
    exact ((Lp.coeFn_add _ _).trans ((extendFn_ae f).add (extendFn_ae g))).symm
  map_smul' c f := by
    apply Lp.ext
    refine ((extendFn_ae _).trans ((ae_eq_restrict_iff_indicator_ae_eq measurableSet_Ici).mp
      (Lp.coeFn_smul c f))).trans ?_
    change (Ici 0).indicator (fun x => c • f x) =ᵐ[volume] _
    rw [Set.indicator_const_smul]
    exact ((Lp.coeFn_smul c _).trans ((extendFn_ae f).const_smul c)).symm

private theorem extend_isometry (f : HalfL2) : ‖extendLinear f‖ = ‖f‖ := by
  change ‖extendFn f‖ = ‖f‖
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (extendFn_ae f),
    eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Ici]

/-- The isometric zero extension, not an arbitrary choice of values at negative times. -/
def halfExtend : HalfL2 →L[ℝ] SignalL2 := extendLinear.mkContinuous 1
  (fun f => by rw [extend_isometry, one_mul])

theorem halfExtend_ae (f : HalfL2) :
    ⇑(halfExtend f) =ᵐ[volume] (Ici 0).indicator f := extendFn_ae f

theorem norm_halfExtend_apply (f : HalfL2) : ‖halfExtend f‖ = ‖f‖ := extend_isometry f

theorem halfRestrict_halfExtend (f : HalfL2) : halfRestrict (halfExtend f) = f := by
  apply Lp.ext
  exact ((halfRestrict_ae _).trans (ae_restrict_of_ae (halfExtend_ae f))).trans
    (indicator_ae_eq_restrict measurableSet_Ici)

variable {h d : ℝ}

/-- Actual windows do not see the representative at negative times. -/
theorem Schedule.output_congr_half (S : Schedule h d) {f g : ℝ → ℝ}
    (hfg : f =ᵐ[volume.restrict (Ici 0)] g) : S.output f = S.output g := by
  rw [← S.output_zero_extend f, ← S.output_zero_extend g]
  exact S.output_congr ((ae_eq_restrict_iff_indicator_ae_eq measurableSet_Ici).mp hfg)

theorem Schedule.output_of_neg (S : Schedule h d) (f : ℝ → ℝ) {t : ℝ} (ht : t < 0) :
    S.output f t = 0 := by
  simp [Schedule.output, S.window_before (ht.trans_le (S.s0.trans (S.after 0)))]

variable (hh : 0 < h) (hd : 0 ≤ d) (S : Schedule h d)

/-- Signed physical packet error on half-line L². -/
def halfLink : HalfL2 →L[ℝ] HalfL2 := -(halfRestrict.comp ((link hh hd S).comp halfExtend))

theorem halfLink_ae (f : HalfL2) :
    ⇑(halfLink hh hd S f) =ᵐ[volume.restrict (Ici 0)] (fun t => -S.output f t) := by
  have he : S.output (halfExtend f) = S.output f :=
    (S.output_congr (halfExtend_ae f)).trans (S.output_zero_extend f)
  have ha : ⇑(link hh hd S (halfExtend f)) =ᵐ[volume] S.output (halfExtend f) := S.toOperator_ae _ _
  rw [← he]
  exact (Lp.coeFn_neg _).trans (((halfRestrict_ae _).trans (ae_restrict_of_ae ha)).neg)

/-- Reconstruction on the whole line witnesses the reverse norm inequality. -/
theorem halfExtend_halfLink_halfRestrict (f : SignalL2) :
    halfExtend (halfLink hh hd S (halfRestrict f)) = -(link hh hd S f) := by
  apply Lp.ext
  have ha := halfLink_ae hh hd S (halfRestrict f)
  rw [S.output_congr_half (halfRestrict_ae f)] at ha
  have hb : ⇑(link hh hd S f) =ᵐ[volume] S.output f := S.toOperator_ae _ _
  refine ((halfExtend_ae _).trans
    ((ae_eq_restrict_iff_indicator_ae_eq measurableSet_Ici).mp ha)).trans ?_
  refine EventuallyEq.trans ?_ ((Lp.coeFn_neg _).trans hb.neg).symm
  apply Eventually.of_forall
  intro t
  by_cases ht : t ∈ Ici (0 : ℝ)
  · exact indicator_of_mem ht _
  · simp [indicator_of_notMem ht, Pi.neg_apply, S.output_of_neg f (lt_of_not_ge ht)]

/-- Comparison is exact for each schedule, not merely for the worst case. -/
theorem norm_halfLink : ‖halfLink hh hd S‖ = ‖link hh hd S‖ := by
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro f
    change ‖-(halfRestrict (link hh hd S (halfExtend f)))‖ ≤ _
    rw [norm_neg, ← norm_halfExtend_apply f]
    exact (norm_halfRestrict_apply_le _).trans ((link hh hd S).le_opNorm _)
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro f
    calc ‖link hh hd S f‖ = ‖halfLink hh hd S (halfRestrict f)‖ := by
           rw [← norm_halfExtend_apply, halfExtend_halfLink_halfRestrict, norm_neg]
         _ ≤ ‖halfLink hh hd S‖ * ‖halfRestrict f‖ := (halfLink hh hd S).le_opNorm _
         _ ≤ _ := mul_le_mul_of_nonneg_left (norm_halfRestrict_apply_le f) (norm_nonneg _)

/-- On the physical time axis the legal uniform schedule still attains the maximum. -/
theorem half_class_maximum {z : ℝ} (hz : IsSharpRoot h d z)
    (A : Set (Schedule h d)) (hU : uniform h d hh hd ∈ A) :
    IsGreatest ((fun T => ‖halfLink hh hd T‖) '' A) (h/(2*z)) := by
  simpa only [norm_halfLink] using class_maximum hh hd hz A hU

/-- Sharp gain for the signed error operator on the original class of physical schedules. -/
theorem half_phase_one {h d l δ H : ℝ} (hl : 0 < l) (hlh : l ≤ h) (hδ : 0 ≤ δ) (hδd : δ ≤ d)
    (hH : h+d ≤ H) :
    let hh := hl.trans_le hlh
    let hd := hδ.trans hδd
    ∃! z : ℝ, IsSharpRoot h d z ∧
      sSup ((fun T => ‖halfLink hh hd T‖) '' {T : Schedule h d | Original l δ H T}) =
        ‖halfLink hh hd (uniform h d hh hd)‖ ∧
      ‖halfLink hh hd (uniform h d hh hd)‖ = h/(2*z) := by
  simpa only [norm_halfLink] using phase_one hl hlh hδ hδd hH

end JFI
