import Named.VectorSpace
import WeightedAB.Main

open Set MeasureTheory Filter
noncomputable section
namespace JFID

/-- Lift one and the same scalar operator to all packet channels. -/
private def diagonal (n : ℕ) (T : JFI.HalfL2 →L[ℝ] JFI.HalfL2) : VecChannels n →L[ℝ] VecChannels n :=
  ((PiLp.continuousLinearEquiv 2 ℝ _).symm : (Fin n → JFI.HalfL2) ≃L[ℝ] VecChannels n).toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i => T.comp (PiLp.proj 2 _ i))

@[simp] private theorem diagonal_apply {n : ℕ} (T : JFI.HalfL2 →L[ℝ] JFI.HalfL2)
    (x : VecChannels n) (i : Fin n) : diagonal n T x i = T (x i) := rfl

private theorem norm_diagonal {n : ℕ} (hn : 0 < n) (T : JFI.HalfL2 →L[ℝ] JFI.HalfL2) :
    ‖diagonal n T‖ = ‖T‖ := by
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro x
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
    rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [← mul_pow]
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr (T.le_opNorm (x i))
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro x
    let i : Fin n := ⟨0,hn⟩
    have he : diagonal n T (PiLp.single 2 i x) = PiLp.single 2 i (T x) := by
      ext1 j
      by_cases hj : j = i <;> simp [hj]
    simpa only [he, PiLp.norm_single] using (diagonal n T).le_opNorm (PiLp.single 2 i x)

variable {h d α : ℝ} {n : ℕ}

/-- The signed, weighted common-clock operator on the actual Euclidean-valued half-line L². -/
def vecLink (n : ℕ) (hh : 0 < h) (hd : 0 ≤ d) (ha : 0 ≤ α) (S : JFI.Schedule h d) :
    VecHalfL2 n →L[ℝ] VecHalfL2 n :=
  ((vecChannelsEquiv n).symm : VecChannels n →L[ℝ] VecHalfL2 n).comp
    ((diagonal n (JFIWeighted.weightedHalfLink hh hd ha S)).comp (vecChannelsEquiv n : VecHalfL2 n →L[ℝ] VecChannels n))

theorem norm_vecLink (hn : 0 < n) (hh : 0 < h) (hd : 0 ≤ d) (ha : 0 ≤ α) (S : JFI.Schedule h d) :
    ‖vecLink n hh hd ha S‖ = ‖JFIWeighted.weightedHalfLink hh hd ha S‖ := by
  simp only [vecLink, ContinuousLinearMap.opNorm_linearIsometryEquiv_comp,
    ContinuousLinearMap.opNorm_comp_linearIsometryEquiv, norm_diagonal hn]

private theorem vecLink_channel (hh : 0 < h) (hd : 0 ≤ d) (ha : 0 ≤ α) (S : JFI.Schedule h d)
    (x : VecHalfL2 n) (i : Fin n) :
    vecChannelsEquiv n (vecLink n hh hd ha S x) i =
      JFIWeighted.weightedHalfLink hh hd ha S (vecChannelsEquiv n x i) := by
  change vecChannelsEquiv n ((vecChannelsEquiv n).symm _) i = _
  rw [LinearIsometryEquiv.apply_symm_apply]
  rfl

/-- Projection of a physical vector integral, including the change of L² representatives.
The finite window lies inside the half-line; no negative-time values of the input matter. -/
private theorem integral_channel (x : VecHalfL2 n) (i : Fin n) {a t : ℝ} (ha : 0 ≤ a) (hat : a ≤ t) :
    (∫ v in a..t, Real.exp (α*(t-v)) * vecChannelsEquiv n x i v) =
      (∫ v in a..t, Real.exp (α*(t-v)) • x v) i := by
  have hsub : Ioc a t ⊆ Ici 0 := fun v hv => ha.trans hv.1.le
  have hμ := Measure.restrict_mono_set volume hsub
  have hx : IntervalIntegrable (⇑x) volume a t :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hat).mpr (((Lp.memLp x).mono_measure hμ).integrable (by norm_num))
  have hw : IntervalIntegrable (fun v => Real.exp (α*(t-v)) • x v) volume a t :=
    hx.continuousOn_smul (by fun_prop)
  let P : JFI.PacketVector n →L[ℝ] ℝ := EuclideanSpace.proj i
  change _ = P (∫ v in a..t, Real.exp (α*(t-v)) • x v)
  rw [← P.intervalIntegral_comp_comm hw]
  apply intervalIntegral.integral_congr_ae_restrict
  rw [uIoc_of_le hat]
  filter_upwards [(vecChannelsEquiv_ae x i).filter_mono (ae_mono hμ)] with v hv
  change Real.exp (α*(t-v)) * (vecChannelsEquiv n x i) v = Real.exp (α*(t-v)) * x v i
  rw [hv]

/-- One conull set for the startup and all holding intervals, in the Euclidean space itself. -/
theorem vec_protocol (hh : 0 < h) (hd : 0 ≤ d) (ha : 0 ≤ α) (S : JFI.Schedule h d)
    (x : VecHalfL2 n) : ∀ᵐ t ∂volume.restrict (Ici 0),
      (t < S.a 0 → vecLink n hh hd ha S x t = 0) ∧
      (∀ k : ℕ, t ∈ Ico (S.a k) (S.a (k+1)) → vecLink n hh hd ha S x t =
        -(∫ v in S.s k..t, Real.exp (α*(t-v)) • x v)) := by
  let y := vecLink n hh hd ha S x
  have out (i : Fin n) : ⇑(JFIWeighted.weightedHalfLink hh hd ha S (vecChannelsEquiv n x i))
      =ᵐ[volume.restrict (Ici 0)] fun t => y t i := by
    rw [← vecLink_channel]
    exact vecChannelsEquiv_ae y i
  filter_upwards [ae_all_iff.mpr out,
    ae_all_iff.mpr (fun (i : Fin n) => JFIWeighted.half_protocol hh hd ha S (vecChannelsEquiv n x i))] with t hout hp
  constructor
  · intro ht
    ext1 i
    exact (hout i).symm.trans ((hp i).1 ht)
  · intro k hk
    ext1 i
    exact (hout i).symm.trans (((hp i).2 k hk).trans (congrArg Neg.neg
      (integral_channel x i (S.s0.trans (S.inc.monotone (Nat.zero_le k))) ((S.after k).trans hk.1))))

/-- The scalar equality holds schedule by schedule. Under the original budgets the same
uniform schedule actually attains the greatest Euclidean Bochner operator norm. -/
theorem vector_family (hn : 0 < n) {l δ H : ℝ} (hl : 0 < l) (hlh : l ≤ h)
    (hδ : 0 ≤ δ) (hδd : δ ≤ d) (hH : h+d ≤ H) (ha : 0 ≤ α) :
    let hh := hl.trans_le hlh
    let hd := hδ.trans hδd
    let U := JFI.uniform h d hh hd
    let A := {S : JFI.Schedule h d | JFI.Original l δ H S}
    (∀ S, ‖vecLink n hh hd ha S‖ = ‖JFIWeighted.weightedHalfLink hh hd ha S‖) ∧ U ∈ A ∧
      (∀ S ∈ A, ‖vecLink n hh hd ha S‖ ≤ ‖vecLink n hh hd ha U‖) ∧
      IsGreatest ((fun S => ‖vecLink n hh hd ha S‖) '' A) ‖vecLink n hh hd ha U‖ := by
  refine ⟨norm_vecLink hn _ _ ha, ?_⟩
  simpa only [norm_vecLink hn] using JFIWeighted.phaseB hl hlh hδ hδd hH ha

end JFID
