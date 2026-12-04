import JFI.Envelope
import JFI.Packing
import JFI.Lower
import JFI.Cell
import JFI.Root
import JFI.Operator

open Set MeasureTheory
noncomputable section
namespace JFI

/-- Upper bound for every physical packet sequence, not just for the periodic sequence. -/
theorem schedule_upper {h d γ : ℝ} (hh : 0 < h) (hd : 0 ≤ d) (hg : 0 ≤ γ)
    (P : Profile h d γ) (S : Schedule h d) : IsGain S γ := by
  let G := S.extension hh
  exact schedule_gain_of_packing S G P hd hg (S.window_subset hh)
    (packing_row_integrable G P hd) (packing_col_integrable G P hd)
    (packing_row G P hh hd) (packing_col G P hh hd)

def turns (h d : ℝ) : ℕ := ⌊d / h⌋₊
def fraction (h d : ℝ) : ℝ := d / h - (turns h d : ℝ)

def IsSharpRoot (h d z : ℝ) : Prop :=
  z ∈ Ioc 0 (Real.pi / 4) ∧ residual (turns h d) (fraction h d) z = 0

theorem unique_sharp_root {h d : ℝ} (hh : 0 < h) (hd : 0 ≤ d) : ∃! z, IsSharpRoot h d z := by
  obtain ⟨hβ, hβ', _⟩ := delay_floor_split hh hd
  exact root_unique hβ hβ'

private theorem profile_of_root {h d z : ℝ} (hh : 0 < h) (hd : 0 ≤ d) (hz : IsSharpRoot h d z) :
    Nonempty (Profile h d (h/(2*z))) := by
  let m := turns h d
  let β := fraction h d
  obtain ⟨hβ, hβ', he⟩ := delay_floor_split hh hd
  have h0 : 0 ≤ β*h := mul_nonneg hβ hh.le
  have hβlt : β < 1 := hβ'
  have hlt : β*h < h := by simpa only [one_mul] using mul_lt_mul_of_pos_right hβlt hh
  have hr : residual m (β*h/h) z = 0 := by simpa [hh.ne', m, β] using hz.2
  obtain ⟨K⟩ := cellData_of_residual hh h0 hlt hz.1.1 hz.1.2 hr
  exact ⟨K.toProfile hh ⟨h0,hlt.le⟩ he⟩

/-- With the scalar root as input, all physical schedules have that upper gain, and
    any bound on the legal uniform schedule must be at least as large. -/
theorem two_sided {h d z : ℝ} (hh : 0 < h) (hd : 0 ≤ d) (hz : IsSharpRoot h d z) :
    (∀ S : Schedule h d, IsGain S (h/(2*z))) ∧
    ∀ C : ℝ, IsGain (uniform h d hh hd) C → h/(2*z) ≤ C := by
  obtain ⟨P⟩ := profile_of_root hh hd hz
  have hg : 0 < h/(2*z) := div_pos hh (mul_pos (by norm_num) hz.1.1)
  exact ⟨schedule_upper hh hd hg.le P, fun _ => uniform_lower hh hd hg P⟩

def sharpRoot (h d : ℝ) (hh : 0 < h) (hd : 0 ≤ d) : ℝ := (unique_sharp_root hh hd).exists.choose

theorem sharpRoot_spec {h d : ℝ} (hh : 0 < h) (hd : 0 ≤ d) : IsSharpRoot h d (sharpRoot h d hh hd) :=
  (unique_sharp_root hh hd).exists.choose_spec

/-- Continuous linear window-integral on real L²; the proven upper bound is used
    solely for continuity. Its action on a signal is independent of that witness. -/
def link {h d : ℝ} (hh : 0 < h) (hd : 0 ≤ d) (S : Schedule h d) : SignalL2 →L[ℝ] SignalL2 :=
  S.toOperator ((two_sided hh hd (sharpRoot_spec hh hd)).1 S)

theorem norm_le_sharp {h d z : ℝ} (hh : 0 < h) (hd : 0 ≤ d) (hz : IsSharpRoot h d z) (S : Schedule h d) :
    ‖link hh hd S‖ ≤ h/(2*z) := by
  have hg : 0 ≤ h/(2*z) := (div_pos hh (mul_pos (by norm_num) hz.1.1)).le
  exact (S.norm_toOperator_le_iff _ hg).mpr ((two_sided hh hd hz).1 S)

theorem uniform_norm_eq {h d z : ℝ} (hh : 0 < h) (hd : 0 ≤ d) (hz : IsSharpRoot h d z) :
    ‖link hh hd (uniform h d hh hd)‖ = h/(2*z) := by
  let U := uniform h d hh hd
  apply le_antisymm (norm_le_sharp hh hd hz U)
  apply (two_sided hh hd hz).2
  exact (U.norm_toOperator_le_iff _ (norm_nonneg (link hh hd U))).mp le_rfl

/-- The original protocol with explicit lower gap and delay bounds and startup window.
    The extended schedule class above imposed only a strictly increasing cofinal source. -/
def Original {h d : ℝ} (l δ H : ℝ) (S : Schedule h d) : Prop :=
  (∀ k, l ≤ S.s (k+1)-S.s k) ∧ (∀ k, δ ≤ S.a k-S.s k) ∧ h+d ≤ S.a 0 ∧ S.a 0 ≤ H

theorem uniform_original {h d l δ H : ℝ} (hh : 0 < h) (hd : 0 ≤ d) (hl : l ≤ h)
    (hδ : δ ≤ d) (hH : h+d ≤ H) : Original l δ H (uniform h d hh hd) := by
  constructor
  · intro k; change l ≤ ((k+1 : ℕ):ℝ)*h+h-((k:ℝ)*h+h); push_cast; linarith
  refine ⟨?_,?_,?_⟩
  · intro k; change δ ≤ (k:ℝ)*h+h+d-((k:ℝ)*h+h); linarith
  · simp [uniform]
  · simpa [uniform] using hH

/-- For any timing subclass containing the maximal uniform schedule, its *actual*
    induced norms attain a maximum on that schedule. -/
theorem class_maximum {h d z : ℝ} (hh : 0 < h) (hd : 0 ≤ d) (hz : IsSharpRoot h d z)
    (A : Set (Schedule h d)) (hU : uniform h d hh hd ∈ A) :
    IsGreatest ((fun S => ‖link hh hd S‖) '' A) (h/(2*z)) := by
  refine ⟨⟨_,hU,uniform_norm_eq hh hd hz⟩,?_⟩
  rintro _ ⟨S, _, rfl⟩
  exact norm_le_sharp hh hd hz S

/-- Phase I. The sole physical branch has a unique root. On the original admissible
    schedules the supremum of real L² operator norms equals the uniform norm and h/(2z). -/
theorem phase_one {h d l δ H : ℝ} (hl : 0 < l) (hlh : l ≤ h) (hδ : 0 ≤ δ) (hδd : δ ≤ d)
    (hH : h+d ≤ H) :
    let hh := hl.trans_le hlh
    let hd := hδ.trans hδd
    ∃! z : ℝ, IsSharpRoot h d z ∧
      sSup ((fun S => ‖link hh hd S‖) '' {S : Schedule h d | Original l δ H S}) =
        ‖link hh hd (uniform h d hh hd)‖ ∧
      ‖link hh hd (uniform h d hh hd)‖ = h/(2*z) := by
  dsimp only
  let hh := hl.trans_le hlh
  let hd := hδ.trans hδd
  obtain ⟨z,hz,hu⟩ := unique_sharp_root hh hd
  have hmax := class_maximum hh hd hz {S : Schedule h d | Original l δ H S}
    (uniform_original hh hd hlh hδd hH)
  have he := uniform_norm_eq hh hd hz
  exact ⟨z, ⟨hz, hmax.csSup_eq.trans he.symm, he⟩, fun y hy => hu y hy.1⟩

end JFI
