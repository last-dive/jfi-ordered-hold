import WeightedAB.Half

open Set MeasureTheory
noncomputable section
namespace JFIWeighted

/-- A: the signed physical action on the true half-line L² space at any nonnegative
    exponent. At exponent zero, the continuous linear maps themselves agree. -/
theorem phaseA {h d α : ℝ} (hh : 0<h) (hd : 0≤d) (ha : 0≤α) (S : JFI.Schedule h d) :
    (∀ f : JFI.HalfL2, ∀ᵐ t ∂volume.restrict (Ici (0:ℝ)),
      (t < S.a 0 → (weightedHalfLink hh hd ha S f) t = 0) ∧
      ∀ k : ℕ, t ∈ Ico (S.a k) (S.a (k+1)) →
        (weightedHalfLink hh hd ha S f) t = -(∫ v in S.s k..t, Real.exp (α*(t-v))*f v)) ∧
    weightedHalfLink hh hd (le_refl (0:ℝ)) S = JFI.halfLink hh hd S :=
  ⟨half_protocol hh hd ha S, half_zero hh hd S⟩

end JFIWeighted
