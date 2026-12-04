import Named.LMIMono
import Mathlib.Topology.Instances.Matrix

noncomputable section
open Matrix Filter Set Metric
open scoped Matrix Topology
namespace JFID.CL

/-- Positive definiteness persists along continuous symmetric finite matrix families.
Only the unit sphere must be tested, so the neighborhood is uniform in the vector. -/
theorem lmi_eventually_posDef {ι T : Type*} [Fintype ι] [TopologicalSpace T]
    {A : T → Matrix ι ι ℝ} {s : T} (hc : Continuous A) (hs : ∀ t, (A t).IsSymm)
    (hp : (A s).PosDef) : ∀ᶠ t in 𝓝 s, (A t).PosDef := by
  let Q (p : T × (ι → ℝ)) := quad (A p.1) p.2
  have hcont : Continuous Q := continuous_snd.dotProduct ((hc.comp continuous_fst).matrix_mulVec continuous_snd)
  let K := sphere (0 : ι → ℝ) 1
  have hsub : ({s} : Set T) ×ˢ K ⊆ Q ⁻¹' Ioi 0 := by
    rintro ⟨s', z⟩ ⟨(rfl : s' = s), hz⟩
    have hn : z ≠ 0 := by
      intro h; subst z; simp [K] at hz
    simpa [Q, quad] using hp.dotProduct_mulVec_pos hn
  obtain ⟨u, v, hu, _, hsu, hKv, huv⟩ := generalized_tube_lemma isCompact_singleton
    (isCompact_sphere _ _) (isOpen_Ioi.preimage hcont) hsub
  filter_upwards [hu.mem_nhds (singleton_subset_iff.mp hsu)] with t ht
  apply PosDef.of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.mpr (hs t))
  intro z hz
  have hzK : ‖z‖⁻¹ • z ∈ K := mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm hz)
  have hnorm : 0 < quad (A t) (‖z‖⁻¹ • z) := huv (mk_mem_prod ht (hKv hzK))
  simp only [quad, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul] at hnorm
  have hzpos := inv_nonneg.mpr (norm_nonneg z)
  simpa using pos_of_mul_pos_right (pos_of_mul_pos_right hnorm hzpos) hzpos

variable {m : ℕ} {n : Fin m → ℕ}

/-- Every sufficiently small perturbation on the exponential-inflation path works,
with the exact same decision matrices. -/
theorem lmi_inflate_nhds (C D P : Mat n) (R : Weights n) (γ : Fin m → ℝ) (B : Budget m)
    (hP : P.IsSymm) (hR : ∀ i, (R i).IsSymm) (hL : (-lmi C D P R γ 0).PosDef) :
    ∀ᶠ η : ℝ in 𝓝 0, (-lmi C D P R (fun i => Real.exp (η * (B.h i + B.d i)) * γ i) η).PosDef := by
  apply lmi_eventually_posDef
  · unfold lmi
    fun_prop
  · intro t; exact (lmi_symm _ _ _ _ _ _ hP hR).neg
  · simpa using hL

theorem lmi_inflate (C D P : Mat n) (R : Weights n) (γ : Fin m → ℝ) (B : Budget m)
    (hP : P.IsSymm) (hR : ∀ i, (R i).IsSymm) (hL : (-lmi C D P R γ 0).PosDef) :
    ∃ η > 0, (-lmi C D P R (fun i => Real.exp (η * (B.h i + B.d i)) * γ i) η).PosDef := by
  have h := (lmi_inflate_nhds C D P R γ B hP hR hL).filter_mono (nhdsWithin_le_nhds (s := Ioi 0))
  have hpos : ∀ᶠ η : ℝ in 𝓝[>] 0, 0 < η := self_mem_nhdsWithin
  exact (hpos.and h).exists

end JFID.CL
