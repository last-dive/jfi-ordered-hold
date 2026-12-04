import JFI.HalfSpace

open Set MeasureTheory
noncomputable section
namespace JFI

/-- Identification with the original, signed physical error. The statement is
    a.e. because `f` and the output are elements of the actual half-line L² space. -/
theorem halfLink_on_protocol {h d : ℝ} (hh : 0<h) (hd : 0≤d) (S : Schedule h d) (f : HalfL2) :
    ∀ᵐ t ∂volume.restrict (Ici (0:ℝ)),
      (t < S.a 0 → (halfLink hh hd S f) t = 0) ∧
      ∀ k : ℕ, t ∈ Ico (S.a k) (S.a (k+1)) →
        (halfLink hh hd S f) t = -(∫ v in S.s k..t, f v) := by
  filter_upwards [halfLink_ae hh hd S f] with t ht
  constructor
  · intro hbefore; rw [ht]; simp [Schedule.output,S.window_before hbefore]
  · intro k hk; rw [ht]; change -(∫ v in S.window t, f v) = _
    rw [S.window_holding k hk, intervalIntegral.integral_of_le ((S.after k).trans hk.1)]

/-- Main result, with no spectral, Schur, profile, cutoff-input or scalar-root assumptions.
    The lower sampling/delay bounds and the original first-delivery window are explicit.
    The norm is mathlib's operator norm on real L²([0,∞)); the sign is the physical sign. -/
theorem phaseOne {h d l δ H : ℝ}
    (hl : 0 < l) (hlh : l ≤ h) (hδ : 0 ≤ δ) (hδd : δ ≤ d) (hH : h+d ≤ H) :
    let hh := hl.trans_le hlh
    let hd := hδ.trans hδd
    let m := ⌊d/h⌋₊
    let β := d/h - (m:ℝ)
    let root := fun z : ℝ => z ∈ Ioc 0 (Real.pi/4) ∧
      2*((m:ℝ)+1)*Real.sin z - Real.cos z - Real.sin ((1-2*β)*z) = 0
    let gains := (fun S => ‖halfLink hh hd S‖) '' {S : Schedule h d | Original l δ H S}
    (∃! z, root z) ∧ ∀ z, root z →
      IsGreatest gains (h/(2*z)) ∧ sSup gains = ‖halfLink hh hd (uniform h d hh hd)‖ ∧
      ‖halfLink hh hd (uniform h d hh hd)‖ = h/(2*z) := by
  dsimp only
  let hh := hl.trans_le hlh
  let hd := hδ.trans hδd
  refine ⟨unique_sharp_root hh hd, ?_⟩
  intro z hz
  have hz' : IsSharpRoot h d z := hz
  have e : ‖halfLink hh hd (uniform h d hh hd)‖ = h/(2*z) :=
    (norm_halfLink hh hd _).trans (uniform_norm_eq hh hd hz')
  have mx : IsGreatest ((fun S => ‖halfLink hh hd S‖) '' {S : Schedule h d | Original l δ H S})
      (h/(2*z)) := by
    refine ⟨⟨_, uniform_original hh hd hlh hδd hH, e⟩,?_⟩
    rintro _ ⟨S,_,rfl⟩
    exact (norm_halfLink hh hd S).le.trans (norm_le_sharp hh hd hz' S)
  exact ⟨mx,mx.csSup_eq.trans e.symm,e⟩

end JFI
