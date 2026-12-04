import Riccati.Approx
import Riccati.Compact
import Riccati.Evaluation
import Riccati.FirstPole
import Riccati.Recovery

open Set JFIWeighted
noncomputable section
namespace JFIC

/-- At the physical norm itself (not just at strict upper bounds), the
integral cell equation has a normalized, nonnegative, nondecreasing solution. -/
theorem gain_profile {h d α : ℝ} (hh : 0<h) (hd : 0≤d) (ha : 0≤α) :
    ∃ f : ℝ → ℝ, Good h f ∧ f h = 1 ∧
    ∀ x ∈ Icc 0 h, cell h d α f x = gain hh hd ha * f x :=
  compact_eigen hh hd ha (gain_pos hh hd ha) (approx_exists hh hd ha (gain_pos hh hd ha))

/-- §4.1. The reciprocal of the actual half-line norm satisfies the stated
first-pole equation; no other positive first-branch candidate satisfies it. -/
theorem phaseC {h d α : ℝ} (hh : 0<h) (hd : 0≤d) (ha : 0<α) :
    let b := ‖weightedHalfLink hh hd ha.le (JFI.uniform h d hh hd)‖
    0 < b ∧ Root h d α b⁻¹ ∧ ∀ q, Root h d α q → q = b⁻¹ := by
  obtain ⟨f, good, fh, he⟩ := gain_profile hh hd ha.le
  have hb := gain_pos hh hd ha.le
  have hp := profile_root hh hd ha hb good fh he
  exact ⟨hb, hp, fun _ hq => root_unique hh hd ha hq hp⟩

/-- Evaluate the maximum of the original timing family by its scalar root. -/
theorem family_value {h d l δ H α p : ℝ} (hl : 0<l) (hlh : l≤h) (hδ : 0≤δ) (hδd : δ≤d)
    (hH : h+d≤H) (ha : 0<α) (hp : Root h d α p) :
    let hh := hl.trans_le hlh
    let hd := hδ.trans hδd
    IsGreatest ((fun S => ‖weightedHalfLink hh hd ha.le S‖) ''
      {S : JFI.Schedule h d | JFI.Original l δ H S}) p⁻¹ := by
  dsimp only
  have e := (phaseC (hl.trans_le hlh) (hδ.trans hδd) ha).2.2 p hp
  rw [e, inv_inv]
  exact (phaseB hl hlh hδ hδd hH ha.le).2.2

end JFIC
