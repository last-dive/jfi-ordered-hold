import JFI.Vector
import WeightedAB.Half

open Set MeasureTheory Filter
noncomputable section
namespace JFID

abbrev VecHalfL2 (n : ℕ) := Lp (EuclideanSpace ℝ (Fin n)) 2 (volume.restrict (Ici (0 : ℝ)))
abbrev VecChannels (n : ℕ) := PiLp 2 (fun _ : Fin n => JFI.HalfL2)

variable {n : ℕ}

private def channels (n : ℕ) : VecHalfL2 n →L[ℝ] VecChannels n :=
  ((PiLp.continuousLinearEquiv 2 ℝ _).symm : (Fin n → JFI.HalfL2) ≃L[ℝ] VecChannels n).toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i => (EuclideanSpace.proj i : JFI.PacketVector n →L[ℝ] ℝ).compLpL _ _)

private theorem channels_ae (x : VecHalfL2 n) (i : Fin n) :
    ⇑(channels n x i) =ᵐ[volume.restrict (Ici 0)] fun t => x t i :=
  (EuclideanSpace.proj i : JFI.PacketVector n →L[ℝ] ℝ).coeFn_compLp x

private theorem sq_l2 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x : Lp E 2 (volume.restrict (Ici (0 : ℝ)))) :
    ‖x‖ ^ 2 = ∫ t, ‖x t‖ ^ 2 ∂volume.restrict (Ici 0) := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp only [real_inner_self_eq_norm_sq]

private theorem channels_norm (x : VecHalfL2 n) : ‖channels n x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [PiLp.norm_sq_eq_of_L2, sq_l2 x]
  simp_rw [sq_l2, EuclideanSpace.norm_sq_eq]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro i _
    apply integral_congr_ae
    filter_upwards [channels_ae x i] with t ht using by rw [ht]
  · intro i _
    exact (memLp_two_iff_integrable_sq_norm ((Lp.memLp x).eval_piLp i).1).mp ((Lp.memLp x).eval_piLp i)

/-- Parseval on the physical half-line, with inverse given by pointwise coordinate assembly. -/
def vecChannelsEquiv (n : ℕ) : VecHalfL2 n ≃ₗᵢ[ℝ] VecChannels n := by
  let e : VecHalfL2 n →ₗᵢ[ℝ] VecChannels n := ⟨(channels n).toLinearMap, channels_norm⟩
  apply LinearIsometryEquiv.ofSurjective e
  intro y
  let f (t : ℝ) : JFI.PacketVector n := WithLp.toLp 2 fun i => y i t
  have hf : MemLp f 2 (volume.restrict (Ici 0)) := MemLp.of_eval_piLp fun i => Lp.memLp (y i)
  refine ⟨hf.toLp f, ?_⟩
  ext1 i
  apply Lp.ext
  filter_upwards [channels_ae (hf.toLp f) i, hf.coeFn_toLp] with t ht ht' using
    ht.trans (congrArg (fun z : JFI.PacketVector n => z i) ht')

theorem vecChannelsEquiv_ae (x : VecHalfL2 n) (i : Fin n) :
    ⇑(vecChannelsEquiv n x i) =ᵐ[volume.restrict (Ici 0)] fun t => x t i := channels_ae x i

end JFID
