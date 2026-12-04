import JFI.PhaseOne
import JFI.Protocol

open Set MeasureTheory Filter
noncomputable section
namespace JFI180
abbrev State := ℝ × ℝ
abbrev Path := ℝ → State
abbrev h1 : ℝ := 3/5
abbrev h2 : ℝ := 9/50
abbrev d : ℝ := 3/40
abbrev H : ℝ := 27/40
abbrev rate : ℝ := 1/10000
abbrev g1 : ℝ := 11/25
abbrev g2 : ℝ := 9/50

def wt (t : ℝ) := Real.exp (rate*t)
def euclid (x : State) := Real.sqrt (x.1^2+x.2^2)

structure Timing where
  one : JFI.Schedule h1 d
  two : JFI.Schedule h2 d

def Timing.Legal (S : Timing) : Prop :=
  (∃ l > 0, JFI.Original l 0 H S.one) ∧ (∃ l > 0, JFI.Original l 0 H S.two)

def held {h d' : ℝ} (S : JFI.Schedule h d') (u : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  if ht : S.a 0 ≤ t then f (S.s (S.holding_exists ht).exists.choose) else u

def heldPair (S : Timing) (u : State) (x : Path) (t : ℝ) : State :=
  (held S.one u.1 (fun v => (x v).1) t, held S.two u.2 (fun v => (x v).2) t)

/-- A x + BK xhat for Eq. (101); +14/5 in the second row of A. -/
def plant (x u : State) : State := (-2*x.1-x.2-u.1, (14/5)*x.1+4*x.2-(23/5)*u.2)
def rhs (S : Timing) (u : State) (x : Path) (t : ℝ) := plant (x t) (heldPair S u x t)

/-- Physical solution in integral form. Only the restriction to [0,∞) is physical;
    no differentiability at update times, decay, gain bound or global energy is stipulated. -/
def Solution (S : Timing) (x0 u : State) (x : Path) : Prop :=
  ContinuousOn x (Ici 0) ∧ ∀ t : ℝ, 0 ≤ t → x t = x0 + ∫ v in 0..t, rhs S u x v

def SolutionOn (S : Timing) (x0 u : State) (T : ℝ) (x : Path) : Prop :=
  ContinuousOn x (Icc 0 T) ∧ ∀ t ∈ Icc 0 T, x t = x0 + ∫ v in 0..t, rhs S u x v

def startup {h d' : ℝ} (S : JFI.Schedule h d') (u : ℝ) (f : ℝ → ℝ) (t : ℝ) :=
  if t < S.a 0 then wt t*(u-f t) else 0

def Loc2 (f : ℝ → ℝ) : Prop := ∀ T : ℝ, 0 ≤ T → MemLp f 2 (volume.restrict (Icc 0 T))

def xw (x : Path) (t : ℝ) : State := wt t • x t
def yw (S : Timing) (u : State) (x : Path) (t : ℝ) : State := wt t • rhs S u x t
def vw (S : Timing) (u : State) (x : Path) (t : ℝ) : State := wt t • (heldPair S u x t - x t)

def storage (x : State) := 30*x.1^2+6*x.1*x.2+4*x.2^2
def dstore (x y : State) := (60*x.1+6*x.2)*y.1+(6*x.1+8*x.2)*y.2

def closedY (x e : State) : State := (-3*x.1-x.2-e.1, (14/5)*x.1-(3/5)*x.2-(23/5)*e.2)

def oldQ (p q b r s G1 G2 : ℝ) (x e : State) :=
  let y := closedY x e
  2*((p*x.1+q*x.2)*y.1+(q*x.1+b*x.2)*y.2) + r*(G1^2*y.1^2-e.1^2) + s*(G2^2*y.2^2-e.2^2)

/-- Strict KYP LMI (70) for two scalar channels, as its quadratic form on all nonzero
    [x;e]. P=[[p,q],[q,b]] ranges over all positive definite symmetric matrices. -/
def StaticCert (G1 G2 : ℝ) : Prop :=
  ∃ p q b r s : ℝ, 0<p ∧ 0<p*b-q^2 ∧ 0<r ∧ 0<s ∧
    ∀ x e : State, (x ≠ 0 ∨ e ≠ 0) → oldQ p q b r s G1 G2 x e < 0

def split (h d' : ℝ) := d' + 2*h/Real.pi

end JFI180
