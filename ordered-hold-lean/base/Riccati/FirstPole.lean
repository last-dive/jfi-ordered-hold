import Riccati.Flow
import Riccati.Pole
import Mathlib.Analysis.ODE.ExistUnique

open Set Filter
open scoped Topology
noncomputable section
namespace JFIC

/-- In physical time, the §4.1 solution is finite before the improper integral
`pole`, starts from 1 with the prescribed derivative, and diverges at `pole`.
The assertion makes no use of a real-valued quotient *at* the pole. -/
theorem first_pole_ivp {α p : ℝ} (ha : 0<α) (hp : 0<p) :
    let ρ := fun t => (recipAt α p t)⁻¹
    0 < pole α p ∧ ρ 0 = 1 ∧
    (∀ t ∈ Ico 0 (pole α p), 0 < ρ t ∧
      HasDerivWithinAt ρ (2*α*ρ t + p*(1+(ρ t)^2)) (Ici t) t) ∧
    Tendsto ρ (𝓝[<] (pole α p)) atTop := by
  rw [pole_eq_travel ha hp]
  refine ⟨?_, by simp [branch_recip_zero ha hp], ?_, physical_tendsto_atTop ha hp⟩
  · simpa using travel_strictAnti ha hp (show (0:ℝ) ∈ Icc 0 1 by simp)
      (show (1:ℝ) ∈ Icc 0 1 by simp) zero_lt_one
  · intro t ht
    refine ⟨inv_pos.mpr (recipAt_before ha hp ht).1.1,
      (physical_hasDerivWithinAt ha hp ht).mono_of_mem_nhdsWithin ?_⟩
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht.2)] with s hs hu
    exact ⟨ht.1.trans hs, hu.le⟩

/-- Uniqueness of the physical-time IVP on every compact prefix of its first
branch. A candidate trajectory need not supply positivity or a bound. -/
theorem first_pole_unique {α p u : ℝ} (ha : 0<α) (hp : 0<p) (hu : u < pole α p)
    {f : ℝ → ℝ} (hc : ContinuousOn f (Icc 0 u)) (hi : f 0=1)
    (hd : ∀ t ∈ Ico 0 u, HasDerivWithinAt f (2*α*f t + p*(1+(f t)^2)) (Ici t) t) :
    EqOn f (fun t => (recipAt α p t)⁻¹) (Icc 0 u) := by
  let g := fun t => (recipAt α p t)⁻¹
  let V := fun x : ℝ => 2*α*x + p*(1+x^2)
  have H := first_pole_ivp ha hp
  have hu' := hu.trans_eq (pole_eq_travel ha hp)
  have hg : ContinuousOn g (Icc 0 u) :=
    ((recipAt_continuousOn ha hp).mono (Icc_subset_Icc le_rfl hu'.le)).inv₀
      (fun t ht => (recipAt_before ha hp ⟨ht.1,ht.2.trans_lt hu'⟩).1.1.ne')
  let s := (f '' Icc 0 u) ∪ (g '' Icc 0 u)
  have Hs : IsCompact s := (isCompact_Icc.image_of_continuousOn hc).union
    (isCompact_Icc.image_of_continuousOn hg)
  obtain ⟨K,hK⟩ := (show ContDiff ℝ 1 V by dsimp [V]; fun_prop).locallyLipschitz.locallyLipschitzOn.exists_lipschitzOnWith_of_compact Hs
  apply ODE_solution_unique_of_mem_Icc_right (v := fun _ => V) (s := fun _ => s)
    (fun _ _ => hK) hc hd _ hg _ _ (hi.trans H.2.1.symm)
  · exact fun t ht => Or.inl ⟨t, Ico_subset_Icc_self ht, rfl⟩
  · exact fun t ht => (H.2.2.1 t ⟨ht.1, ht.2.trans hu⟩).2
  · exact fun t ht => Or.inr ⟨t, Ico_subset_Icc_self ht, rfl⟩

/-- Nilpotent transition: the physical half-length ratio has a rational
formula before its pole, without division by a vanishing discriminant. -/
theorem ratio_diag {α L : ℝ} (ha : 0<α) (hL : 0≤L) (ht : L/2 < pole α α) :
    ratio α α L = (1+α*L)/(1-α*L) := by
  rw [pole_diag ha] at ht
  have hμ : 0 ≤ α*L := mul_nonneg ha.le hL
  have hm : 0 < 1-α*L := by nlinarith [(lt_div_iff₀ (show 0 < 2*α by positivity)).mp ht]
  have hplus : 0 < 1+α*L := by linarith
  let y := (1-α*L)/(1+α*L)
  have hy : y ∈ Icc 0 1 := ⟨(div_pos hm hplus).le, (div_le_one hplus).mpr (by linarith)⟩
  have eq : travel α α y = L/2 := by
    rw [travel_diag ha hy]
    have hn : 1+y ≠ 0 := by linarith [hy.1]
    apply (div_eq_iff (mul_ne_zero (mul_ne_zero (by norm_num) ha.ne') hn)).mpr
    dsimp only [y]
    field_simp
    ring
  rw [ratio_of_travel ha ha hy eq, inv_div]

end JFIC
