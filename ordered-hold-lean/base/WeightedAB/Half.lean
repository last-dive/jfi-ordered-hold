import WeightedAB.Whole

open Set MeasureTheory Filter
open scoped ENNReal Topology
noncomputable section
namespace JFIWeighted

/-! Signed restriction and norm reconstruction, adapted from phase I `JFI.HalfSpace`.
Only equality a.e. on the physical half-line is used for inputs to the signed link. -/

variable {h d α : ℝ} (hh : 0 < h) (hd : 0 ≤ d) (ha : 0 ≤ α) (S : JFI.Schedule h d)

/-- The actual signed half-line operator, with isometric zero extension at input. -/
def weightedHalfLink : JFI.HalfL2 →L[ℝ] JFI.HalfL2 :=
  -(JFI.halfRestrict.comp ((wholeLink hh hd ha S).comp JFI.halfExtend))

theorem half_ae (f : JFI.HalfL2) :
    ⇑(weightedHalfLink hh hd ha S f) =ᵐ[volume.restrict (Ici 0)] (fun t => -raw α S f t) := by
  have he : raw α S (JFI.halfExtend f) = raw α S f :=
    (raw_congr α S (JFI.halfExtend_ae f)).trans (raw_zero_extend α S f)
  rw [← he]
  exact (Lp.coeFn_neg _).trans (((JFI.halfRestrict_ae _).trans
    (ae_restrict_of_ae (wholeLink_ae hh hd ha S (JFI.halfExtend f)))).neg)

/-- A single conull set works for startup and for every holding interval, including ties. -/
theorem half_protocol (f : JFI.HalfL2) :
    ∀ᵐ t ∂volume.restrict (Ici 0),
      (t < S.a 0 → weightedHalfLink hh hd ha S f t = 0) ∧
      (∀ k : ℕ, t ∈ Ico (S.a k) (S.a (k+1)) → weightedHalfLink hh hd ha S f t =
        -(∫ v in S.s k..t, Real.exp (α*(t-v))*f v)) := by
  filter_upwards [half_ae hh hd ha S f] with t ht
  change weightedHalfLink hh hd ha S f t = -raw α S f t at ht
  rw [ht]
  exact ⟨fun hb => by rw [raw_before α S f hb, neg_zero], fun k hk => congrArg Neg.neg (raw_active α S f k hk)⟩

/-- Zero weight recovers the *signed* phase-I operator, not just its norm. -/
theorem half_zero : weightedHalfLink hh hd (le_refl 0) S = JFI.halfLink hh hd S := by
  apply ContinuousLinearMap.ext
  intro f
  apply Lp.ext
  have hw := half_ae hh hd (le_refl 0) S f
  rw [raw_zero] at hw
  exact hw.trans (JFI.halfLink_ae hh hd S f).symm

/-- Zero extension of the physical output reconstructs the signed whole-line output. -/
theorem half_reconstruct (f : JFI.SignalL2) :
    JFI.halfExtend (weightedHalfLink hh hd ha S (JFI.halfRestrict f)) =
      -(wholeLink hh hd ha S f) := by
  apply Lp.ext
  have hres := half_ae hh hd ha S (JFI.halfRestrict f)
  rw [raw_congr_half α S (JFI.halfRestrict_ae f)] at hres
  have hwhole := wholeLink_ae hh hd ha S f
  refine ((JFI.halfExtend_ae _).trans
    ((ae_eq_restrict_iff_indicator_ae_eq measurableSet_Ici).mp hres)).trans ?_
  refine EventuallyEq.trans ?_ ((Lp.coeFn_neg _).trans hwhole.neg).symm
  apply Eventually.of_forall
  intro t
  by_cases ht : t ∈ Ici (0 : ℝ)
  · exact indicator_of_mem ht _
  · simp [indicator_of_notMem ht, Pi.neg_apply, raw_of_neg α S f (lt_of_not_ge ht)]

/-- Restriction loses no operator norm, separately for each legal schedule. -/
theorem norm_half : ‖weightedHalfLink hh hd ha S‖ = ‖wholeLink hh hd ha S‖ := by
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro f
    change ‖-(JFI.halfRestrict (wholeLink hh hd ha S (JFI.halfExtend f)))‖ ≤ _
    rw [norm_neg, ← JFI.norm_halfExtend_apply f]
    exact (JFI.norm_halfRestrict_apply_le _).trans ((wholeLink hh hd ha S).le_opNorm _)
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro f
    calc ‖wholeLink hh hd ha S f‖ = ‖weightedHalfLink hh hd ha S (JFI.halfRestrict f)‖ := by
           rw [← JFI.norm_halfExtend_apply, half_reconstruct, norm_neg]
         _ ≤ ‖weightedHalfLink hh hd ha S‖ * ‖JFI.halfRestrict f‖ := (weightedHalfLink hh hd ha S).le_opNorm _
         _ ≤ _ := mul_le_mul_of_nonneg_left (JFI.norm_halfRestrict_apply_le f) (norm_nonneg _)

theorem half_norm_le_iff {C : ℝ} (hC : 0 ≤ C) :
    ‖weightedHalfLink hh hd ha S‖ ≤ C ↔ WGain α S C := by
  rw [norm_half, whole_norm_le_iff hh hd ha S hC]

theorem half_gain_norm : WGain α S ‖weightedHalfLink hh hd ha S‖ :=
  (half_norm_le_iff hh hd ha S (norm_nonneg _)).mp le_rfl

end JFIWeighted
