import WeightedAB.StageA
import WeightedAB.Lower
import WeightedAB.Super
import WeightedAB.SchurBound

open Set MeasureTheory
noncomputable section
namespace JFIWeighted

/-- Every physical schedule is bounded by the actual norm on one legal,
    uniform, maximally delayed schedule; no prescribed numerical radius is needed. -/
theorem le_uniform {h d α : ℝ} (hh : 0 < h) (hd : 0 ≤ d) (ha : 0 ≤ α) (S : JFI.Schedule h d) :
    ‖weightedHalfLink hh hd ha S‖ ≤ ‖weightedHalfLink hh hd ha (JFI.uniform h d hh hd)‖ := by
  let U := JFI.uniform h d hh hd
  let b := ‖weightedHalfLink hh hd ha U‖
  change ‖weightedHalfLink hh hd ha S‖ ≤ b
  have hb : 0 ≤ b := norm_nonneg _
  have hu : WGain α U b := half_gain_norm hh hd ha U
  have hbcell : ∀ f, Good h f → cellNorm h (cell h d α f) ≤ b * cellNorm h f :=
    uniform_cell_bound hh hd ha hu
  by_contra! hbad
  obtain ⟨c,hbc,hcs⟩ := exists_between hbad
  obtain ⟨φ,hgood,hpos,hsuper⟩ := finite_super hh hd ha hb hbc hbcell
  have hc := schedule_gain_of_super hh hd ha (hb.trans hbc.le) φ hgood hpos hsuper S
  exact (not_le_of_gt hcs) ((half_norm_le_iff hh hd ha S (hb.trans hbc.le)).mpr hc)

/-- B: attainment over the entire original class, positive lower source gap,
    optional delay floor, and the original first-application window included. -/
theorem phaseB {h d l δ H α : ℝ} (hl : 0 < l) (hlh : l ≤ h) (hδ : 0 ≤ δ) (hδd : δ ≤ d)
    (hH : h+d ≤ H) (ha : 0 ≤ α) :
    let hh := hl.trans_le hlh
    let hd := hδ.trans hδd
    let U := JFI.uniform h d hh hd
    let A := {S : JFI.Schedule h d | JFI.Original l δ H S}
    U ∈ A ∧ (∀ S ∈ A, ‖weightedHalfLink hh hd ha S‖ ≤ ‖weightedHalfLink hh hd ha U‖) ∧
      IsGreatest ((fun S => ‖weightedHalfLink hh hd ha S‖) '' A) (‖weightedHalfLink hh hd ha U‖) := by
  let hh := hl.trans_le hlh
  let hd := hδ.trans hδd
  let U := JFI.uniform h d hh hd
  have hU : JFI.Original l δ H U := JFI.uniform_original hh hd hlh hδd hH
  refine ⟨hU, fun S _ => le_uniform hh hd ha S, ⟨⟨U,hU,rfl⟩,?_⟩⟩
  rintro _ ⟨S,_,rfl⟩
  exact le_uniform hh hd ha S

end JFIWeighted
