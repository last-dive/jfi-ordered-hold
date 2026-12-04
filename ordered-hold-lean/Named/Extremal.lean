import Named.Rows
import Named.CompactOp
import Named.KernelSlice
import Named.Symmetry
import Named.Eigen
import Named.Vector

open Set MeasureTheory Module.End
noncomputable section
namespace JFID

/-- In particular (4) is a square-integrable kernel, despite its jump lines. -/
theorem square_integrable_kernel {h d α : ℝ} (hh : 0<h) (hd : 0≤d) (ha : 0≤α) :
    MemLp (fun z : ℝ × ℝ => kernel h d α z.1 z.2) 2 ((μ h).prod (μ h)) := by
  obtain ⟨M, _, hM⟩ := kernel_bound hh hd ha
  apply MemLp.of_bound (kernel_meas h d α).aestronglyMeasurable M
  have hc : ∀ᵐ u ∂μ h, u ∈ Icc (0:ℝ) h :=
    (ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := 0) (b := h))).mono
      (fun _ hu => ⟨hu.1.le,hu.2.le⟩)
  filter_upwards [Measure.quasiMeasurePreserving_fst.tendsto_ae hc,
    Measure.quasiMeasurePreserving_snd.tendsto_ae hc] with z hu hw using hM _ hu _ hw

/-- Every displayed integral row on the closed cell is genuinely integrable on L² inputs. -/
theorem integrable_row_input {h d α : ℝ} (hh : 0<h) (hd : 0≤d) (ha : 0≤α)
    (f : CellSpace h) {u : ℝ} (hu : u ∈ Icc 0 h) : Integrable (fun w => kernel h d α u w * f w) (μ h) := by
  obtain ⟨r⟩ := kernel_rows hh hd ha
  have eq := r.spec ⟨u,hu⟩
  exact (((Lp.memLp (r.row ⟨u,hu⟩)).integrable_mul (Lp.memLp f)).congr
    (eq.mul (Filter.EventuallyEq.rfl (f := (⇑f)))) )

private theorem realizes_kernel {h d α : ℝ} (hh : 0<h) (hd : 0≤d) (ha : 0≤α) :
    ∃ K : CellSpace h →L[ℝ] CellSpace h, Acts d α K ∧ IsCompactOperator K :=
  compact_of_rows hh (Classical.choice (kernel_rows hh hd ha))

/-- The unique bounded operator on the true cell L² with action (4). Its
definition uses explicit rows, not a prescribed norm or a spectral witness. -/
def cellK {h d α : ℝ} (hh : 0<h) (hd : 0≤d) (ha : 0≤α) : CellSpace h →L[ℝ] CellSpace h :=
  (realizes_kernel hh hd ha).choose

theorem cellK_acts {h d α : ℝ} (hh : 0<h) (hd : 0≤d) (ha : 0≤α) : Acts d α (cellK hh hd ha) :=
  (realizes_kernel hh hd ha).choose_spec.1

theorem cellK_unique {h d α : ℝ} (hh : 0<h) (hd : 0≤d) (ha : 0≤α)
    {K : CellSpace h →L[ℝ] CellSpace h} (act : Acts d α K) : K = cellK hh hd ha := by
  apply ContinuousLinearMap.ext; intro f
  apply Lp.ext
  filter_upwards [act f, cellK_acts hh hd ha f] with u h₁ h₂ using h₁.trans h₂.symm

theorem cellK_compact {h d α : ℝ} (hh : 0<h) (hd : 0≤d) (ha : 0≤α) :
    IsCompactOperator (cellK hh hd ha) := (realizes_kernel hh hd ha).choose_spec.2

theorem cellK_selfAdjoint {h d α : ℝ} (hh : 0<h) (hd : 0≤d) (ha : 0≤α) :
    IsSelfAdjoint (cellK hh hd ha) :=
  symmetric_of_acts hh (cellK_acts hh hd ha) (kernel_meas h d α) (kernel_bound hh hd ha)

theorem cellK_spectrum {h d α : ℝ} (hh : 0<h) (hd : 0≤d) (ha : 0≤α) :
    IsGreatest {s : ℝ | HasEigenvalue (cellK hh hd ha).toLinearMap s} (JFIC.gain hh hd ha) ∧
    ‖cellK hh hd ha‖ = JFIC.gain hh hd ha :=
  spectral_of_acts hh hd ha (cellK_acts hh hd ha) (cellK_selfAdjoint hh hd ha)
    (cellK_compact hh hd ha) (fun _ hf _ hu => kernel_cell hh hd hf hu)

/-- Manuscript Theorem 1: scalar maximum, explicit compact self-adjoint
kernel's largest eigenvalue, and the common-clock Euclidean vector maximum. -/
theorem theoremOne {h d l δ H α : ℝ} (hl : 0<l) (hlh : l≤h) (hδ : 0≤δ) (hδd : δ≤d)
    (hH : h+d≤H) (ha : 0≤α) :
    let hh := hl.trans_le hlh
    let hd := hδ.trans hδd
    let U := JFI.uniform h d hh hd
    let A := {S : JFI.Schedule h d | JFI.Original l δ H S}
    let b := ‖JFIWeighted.weightedHalfLink hh hd ha U‖
    let K := cellK hh hd ha
    U ∈ A ∧ IsGreatest ((fun S => ‖JFIWeighted.weightedHalfLink hh hd ha S‖) '' A) b ∧
    Acts d α K ∧ IsCompactOperator K ∧ IsSelfAdjoint K ∧
    IsGreatest {s : ℝ | HasEigenvalue K.toLinearMap s} b ∧ ‖K‖=b ∧
    ∀ n : ℕ, 0<n → (∀ S, ‖vecLink n hh hd ha S‖ = ‖JFIWeighted.weightedHalfLink hh hd ha S‖) ∧
      IsGreatest ((fun S => ‖vecLink n hh hd ha S‖) '' A) b := by
  dsimp only
  let hh := hl.trans_le hlh
  let hd := hδ.trans hδd
  obtain ⟨hU,_,hmax⟩ := JFIWeighted.phaseB hl hlh hδ hδd hH ha
  have spec := cellK_spectrum hh hd ha
  refine ⟨hU,hmax,cellK_acts hh hd ha,cellK_compact hh hd ha,cellK_selfAdjoint hh hd ha,
    spec.1,spec.2,?_⟩
  intro n hn
  exact ⟨norm_vecLink hn hh hd ha, by simpa only [norm_vecLink hn] using hmax⟩

end JFID
