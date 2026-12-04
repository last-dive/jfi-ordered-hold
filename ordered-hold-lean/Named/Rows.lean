import Named.RowsBounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Function.L2Space

open Set MeasureTheory Filter
open scoped Topology
noncomputable section
namespace JFID

private theorem rows_ae_cell (h : ℝ) : ∀ᵐ w ∂μ h, w ∈ Ioo 0 h :=
  ae_restrict_mem measurableSet_Ioo

/-- At a fixed row only a countable set of column coordinates can be at a seam. -/
private theorem rows_ae_contAt {h d : ℝ} (hh : 0 < h) (hd : 0 ≤ d) (α : ℝ)
    (u : Icc (0:ℝ) h) : ∀ᵐ w ∂μ h,
      ContinuousAt (fun v : Icc (0:ℝ) h => kernel h d α v w) u := by
  have havoid : ∀ᵐ w ∂(volume : Measure ℝ), ∀ n : ℕ, w ≠ (n:ℝ)*h-u-d :=
    ae_all_iff.mpr fun n => volume.ae_ne _
  filter_upwards [rows_ae_cell h, ae_restrict_of_ae havoid] with w hw hne
  let t := fun v : Icc (0:ℝ) h => ((v:ℝ)+w+d)/h
  let N := ⌊t u⌋₊
  have ht0 : 0 ≤ t u := div_nonneg (by linarith [u.property.1, hw.1]) hh.le
  have hlo : (N:ℝ) < t u := by
    apply lt_of_le_of_ne (Nat.floor_le ht0)
    intro he
    exact hne N (by dsimp [t] at he; have := (eq_div_iff hh.ne').mp he; linarith)
  have hhi : t u < (N:ℝ)+1 := Nat.lt_floor_add_one _
  have ht : Continuous t := by dsimp [t]; fun_prop
  have hev : ∀ᶠ v in 𝓝 u, t v ∈ Ioo (N:ℝ) ((N:ℝ)+1) :=
    ht.continuousAt (Ioo_mem_nhds hlo hhi)
  let S := fun v : Icc (0:ℝ) h => ∑ k ∈ Finset.range N,
      Real.exp (α*((v:ℝ)+w+d-((k:ℝ)+1)*h))
  have hs : Continuous S := by dsimp [S]; fun_prop
  apply hs.continuousAt.congr_of_eventuallyEq
  filter_upwards [hev] with v hv
  have he := Nat.floor_eq_on_Ico N (t v) ⟨hv.1.le, hv.2⟩
  change (∑ k ∈ Finset.range ⌊t v⌋₊, _) = _
  rw [he]

/-- The actual kernel has continuous rows as a map to the real cell `L²` space. -/
theorem kernel_rows {h d α : ℝ} (hh : 0 < h) (hd : 0 ≤ d) (ha : 0 ≤ α) :
    Nonempty (Rows h d α) := by
  obtain ⟨M, _, hb⟩ := kernel_bound hh hd ha
  let K := fun (u : Icc (0:ℝ) h) => kernel h d α u
  have hm (u : Icc (0:ℝ) h) : Measurable (K u) := by
    have H := (kernel_meas h d α).comp (measurable_prodMk_left (β := ℝ) (x := (u:ℝ)))
    exact H
  have hb' (u : Icc (0:ℝ) h) : ∀ᵐ w ∂μ h, |K u w| ≤ M := by
    filter_upwards [rows_ae_cell h] with w hw using hb u u.property w ⟨hw.1.le, hw.2.le⟩
  have hLp (u) : MemLp (K u) 2 (μ h) :=
    MemLp.of_bound (hm u).aestronglyMeasurable M (hb' u)
  let R := fun u => (hLp u).toLp (K u)
  have hR (u) : ⇑(R u) =ᵐ[μ h] K u := (hLp u).coeFn_toLp
  refine ⟨⟨R, continuous_iff_continuousAt.mpr ?_, hR⟩⟩
  intro u
  let D := fun v w => (K v w - K u w)^2
  have heq (v) : (∫ w, D v w ∂μ h) = ‖R v - R u‖^2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (R v) (R u), hR v, hR u] with w hw hv hu
    change (K v w - K u w)^2 = (R v - R u) w * (R v - R u) w
    rw [hw, Pi.sub_apply, hv, hu, sq]
  have hlim : Tendsto (fun v => ∫ w, D v w ∂μ h) (𝓝 u) (𝓝 (∫ _ : ℝ, (0:ℝ) ∂μ h)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => (2*M)^2)
    · apply Eventually.of_forall
      intro v
      exact ((hm v).sub (hm u) |>.pow_const 2).aestronglyMeasurable
    · apply Eventually.of_forall
      intro v
      filter_upwards [hb' v, hb' u] with w hv hu
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact sq_le_sq' (by linarith [(abs_le.mp hv).1, (abs_le.mp hu).2])
        (by linarith [(abs_le.mp hv).2, (abs_le.mp hu).1])
    · exact integrable_const _
    · filter_upwards [rows_ae_contAt hh hd α u] with w hw
      simpa [D, K] using (hw.tendsto.sub (tendsto_const_nhds (x := K u w))).pow 2
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  simpa only [heq, integral_zero, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hlim.sqrt

end JFID
