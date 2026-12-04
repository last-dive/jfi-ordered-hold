import WeightedAB.Main

open Set MeasureTheory
noncomputable section
namespace JFIC

/-- The actual real scalar half-line norm, not a cell eigenvalue by definition. -/
def gain {h d α : ℝ} (hh : 0 < h) (hd : 0 ≤ d) (ha : 0 ≤ α) : ℝ :=
  ‖JFIWeighted.weightedHalfLink hh hd ha (JFI.uniform h d hh hd)‖

def remLen (h d : ℝ) : ℝ := d - (JFI.turns h d : ℝ) * h
def cut (h d : ℝ) : ℝ := h - remLen h d
def Q (h α : ℝ) (m : ℕ) : ℝ := ∑ j ∈ Finset.range (m+1), Real.exp (α*((j:ℝ)*h))
def E (h d α : ℝ) : ℝ := Real.exp (α*d) / Q h α (JFI.turns h d)

/-- Reciprocal speed in the separated Riccati equation. -/
def density (α p w : ℝ) : ℝ := (2*α*w + p*(1+w^2))⁻¹
/-- Time from reciprocal ratio 1 down to y, in the regular chart 0 ≤ y ≤ 1. -/
def travel (α p y : ℝ) : ℝ := ∫ w in y..1, density α p w
/-- The paper's improper integral on (1,∞). Integrability will be proved. -/
def pole (α p : ℝ) : ℝ := ∫ w in Ioi (1:ℝ), density α p w
/-- Before the first pole, this inverse is unique on [0,1]. -/
def recipAt (α p t : ℝ) : ℝ := Function.invFunOn (travel α p) (Icc 0 1) t
/-- R(L;p) is only used at times L/2 strictly before the pole. -/
def ratio (α p L : ℝ) : ℝ := (recipAt α p (L/2))⁻¹

def Root (h d α p : ℝ) : Prop :=
  0 < p ∧ if d = 0 then pole α p = h/2 else
    max (remLen h d) (cut h d)/2 < pole α p ∧
    ratio α p (remLen h d) - (ratio α p (cut h d))⁻¹ = E h d α

def Reflects (f : ℝ → ℝ) (α p a b : ℝ) : Prop :=
  ∀ x ∈ Ioo a b, HasDerivAt f (α*f x + p*f (a+b-x)) x

/-- Uniform normalized approximate eigenfunctions at error 1/(n+1). -/
def Approx (h d α b : ℝ) (n : ℕ) : Prop := ∃ f : ℝ → ℝ,
  JFIWeighted.Good h f ∧ f h = 1 ∧ ∀ x ∈ Icc 0 h,
    |JFIWeighted.cell h d α f x - b*f x| ≤ 1/((n:ℝ)+1)

end JFIC
