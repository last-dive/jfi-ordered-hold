import JFI.HalfSpace
import JFI.Protocol
import JFI.Packing

open Set MeasureTheory Filter
open scoped ENNReal Topology
noncomputable section
namespace JFIWeighted

/-- Positive-sign representative on the physical window. The signed half-line operator is its negative. -/
def raw {h d : ℝ} (α : ℝ) (S : JFI.Schedule h d) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ v in S.window t, Real.exp (α*(t-v)) * f v

def WGain {h d : ℝ} (α : ℝ) (S : JFI.Schedule h d) (c : ℝ) : Prop :=
  0 ≤ c ∧ ∀ f : ℝ → ℝ, MemLp f 2 volume →
    JFI.energy (raw α S f) ≤ ENNReal.ofReal c ^ 2 * JFI.energy f

/-- Reflected full-cell input, read starting at a source boundary. -/
def wprim (h α : ℝ) (φ : ℝ → ℝ) (L : ℝ) : ℝ :=
  ∫ t in 0..L, Real.exp (α*(L-t)) * JFI.per h φ t

def cell (h d α : ℝ) (φ : ℝ → ℝ) (x : ℝ) : ℝ := wprim h α φ (d+x)

/-- A test template only; no eigenfunction or value of a norm is assumed here. -/
structure Good (h : ℝ) (φ : ℝ → ℝ) : Prop where
  cont : ContinuousOn φ (Icc 0 h)
  mono : MonotoneOn φ (Icc 0 h)
  nn : ∀ x ∈ Icc 0 h, 0 ≤ φ x

def cellNorm (h : ℝ) (φ : ℝ → ℝ) : ℝ := Real.sqrt (∫ x in 0..h, (φ x)^2)

end JFIWeighted
