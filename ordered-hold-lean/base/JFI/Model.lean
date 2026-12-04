import Mathlib

open Set MeasureTheory Filter
open scoped ENNReal Topology
noncomputable section
namespace JFI

/-- The physical packet sequence, on the half-line. Startup-specific bounds can be imposed
    as a subclass. No strict separation of the application times is required. -/
structure Schedule (h d : ℝ) where
  s : ℕ → ℝ
  a : ℕ → ℝ
  s0 : 0 ≤ s 0
  inc : StrictMono s
  gap : ∀ k, s (k+1) - s k ≤ h
  unbounded : Tendsto s atTop atTop
  after : ∀ k, s k ≤ a k
  deadline : ∀ k, a k ≤ s k + d
  ordered : Monotone a

def Schedule.window {h d} (S : Schedule h d) (t : ℝ) : Set ℝ :=
  {v | ∃ k : ℕ, S.a k ≤ t ∧ t < S.a (k+1) ∧ S.s k < v ∧ v ≤ t}

def Schedule.output {h d} (S : Schedule h d) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ v in S.window t, f v

/-- Squared L² norm; we use the whole real line with zero physical output before startup.
    No negative-time input enters an actual window. -/
def energy (f : ℝ → ℝ) : ℝ≥0∞ := ∫⁻ t, ‖f t‖ₑ ^ 2

def IsGain {h d : ℝ} (S : Schedule h d) (γ : ℝ) : Prop :=
  0 ≤ γ ∧ ∀ f : ℝ → ℝ, MemLp f 2 volume → energy (S.output f) ≤ ENNReal.ofReal γ ^ 2 * energy f

def uniform (h d : ℝ) (hh : 0 < h) (hd : 0 ≤ d) : Schedule h d where
  s k := (k : ℝ)*h+h
  a k := (k : ℝ)*h+h+d
  s0 := by simpa using hh.le
  inc := by
    intro a b hab
    exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_right (by exact_mod_cast hab) hh) le_rfl
  gap := by intro k; push_cast; linarith
  unbounded := by
    exact ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const hh).atTop_add tendsto_const_nhds
  after := by intro k; exact le_add_of_nonneg_right hd
  deadline := by intro k; rfl
  ordered := by
    intro a b hab
    exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right (by exact_mod_cast hab) hh.le) le_rfl) le_rfl

/-- Source partition on the line (virtual cells are only used in upper estimates). -/
structure Grid (h : ℝ) where
  node : ℤ → ℝ
  cell : ℝ → ℤ
  strict : StrictMono node
  step : ∀ k, node (k+1) - node k ≤ h
  here : ∀ t, node (cell t) ≤ t ∧ t < node (cell t + 1)

def Grid.left {h} (G : Grid h) (t : ℝ) := G.node (G.cell t)
def Grid.right {h} (G : Grid h) (t : ℝ) := G.node (G.cell t + 1)
def Grid.iWeight {h} (G : Grid h) (φ : ℝ → ℝ) (v : ℝ) := φ (G.right v - v)
def Grid.oWeight {h} (G : Grid h) (φ : ℝ → ℝ) (x : ℝ) := φ (x - G.left x)

def phase (h t : ℝ) : ℝ := t - (⌊t/h⌋ : ℤ)*h
def per (h : ℝ) (φ : ℝ → ℝ) (t : ℝ) := φ (h-phase h t)
def prim (h : ℝ) (φ : ℝ → ℝ) (L : ℝ) := ∫ t in 0..L, per h φ t

def residual (m : ℕ) (β z : ℝ) := 2*((m : ℝ)+1)*Real.sin z - Real.cos z - Real.sin ((1-2*β)*z)

structure Profile (h d γ : ℝ) where
  φ : ℝ → ℝ
  cont : ContinuousOn φ (Icc 0 h)
  mono : MonotoneOn φ (Icc 0 h)
  nonneg : ∀ x ∈ Icc 0 h, 0 ≤ φ x
  pos : ∀ x ∈ Ioc 0 h, 0 < φ x
  eqn : ∀ x ∈ Icc 0 h, prim h φ (d+x) = γ*φ x

structure CellData (h b γ : ℝ) (m : ℕ) where
  φ : ℝ → ℝ
  cont : ContinuousOn φ (Icc 0 h)
  mono : MonotoneOn φ (Icc 0 h)
  nonneg : ∀ x ∈ Icc 0 h, 0 ≤ φ x
  pos : ∀ x ∈ Ioc 0 h, 0 < φ x
  leftEq : ∀ x ∈ Icc 0 (h-b), γ*φ x = (m:ℝ)*(∫ t in 0..h, φ t) + ∫ t in h-b-x..h, φ t
  rightEq : ∀ x ∈ Icc (h-b) h, γ*φ x = ((m:ℝ)+1)*(∫ t in 0..h, φ t) + ∫ t in 2*h-b-x..h, φ t

end JFI
