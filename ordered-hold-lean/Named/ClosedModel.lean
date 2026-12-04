import Riccati.Main
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Data.Matrix.ColumnRowPartitioned

noncomputable section
open Set MeasureTheory Matrix
open scoped Matrix
namespace JFID.CL

variable {m : ℕ}
abbrev Idx (n : Fin m → ℕ) := (i : Fin m) × Fin (n i)
abbrev Vec (n : Fin m → ℕ) := Idx n → ℝ
abbrev Mat (n : Fin m → ℕ) := Matrix (Idx n) (Idx n) ℝ
abbrev Weights (n : Fin m → ℕ) := (i : Fin m) → Matrix (Fin (n i)) (Fin (n i)) ℝ

structure Budget (m : ℕ) where
  h : Fin m → ℝ
  d : Fin m → ℝ
  l : Fin m → ℝ
  δ : Fin m → ℝ
  H : ℝ
  hl : ∀ i, 0 < l i
  lh : ∀ i, l i ≤ h i
  hδ : ∀ i, 0 ≤ δ i
  δd : ∀ i, δ i ≤ d i
  startup : ∀ i, h i + d i ≤ H

theorem Budget.hh (B : Budget m) (i) : 0 < B.h i := (B.hl i).trans_le (B.lh i)
theorem Budget.hd (B : Budget m) (i) : 0 ≤ B.d i := (B.hδ i).trans (B.δd i)
def radius (B : Budget m) (α : ℝ) (ha : 0≤α) (i : Fin m) := JFIC.gain (B.hh i) (B.hd i) ha
abbrev Sched (B : Budget m) := (i : Fin m) → JFI.Schedule (B.h i) (B.d i)
def Legal (B : Budget m) (S : Sched B) := ∀ i, JFI.Original (B.l i) (B.δ i) B.H (S i)

variable {n : Fin m → ℕ} {B : Budget m}
/-- Initial held coordinates are independent. The witness is the last applied packet, not the last sampled one. -/
def hold (S : Sched B) (u : Vec n) (x : ℝ → Vec n) (t : ℝ) : Vec n := fun j =>
  if ht : (S j.1).a 0 ≤ t then x ((S j.1).s ((S j.1).holding_exists ht).exists.choose) j else u j

def rhs (C D : Mat n) (S : Sched B) (u : Vec n) (x : ℝ → Vec n) (t : ℝ) : Vec n :=
  C *ᵥ x t + D *ᵥ (hold S u x t - x t)

def Sol (C D : Mat n) (S : Sched B) (x0 u : Vec n) (x : ℝ → Vec n) : Prop :=
  ContinuousOn x (Ici 0) ∧ ∀ t, 0≤t → x t = x0 + ∫ v in 0..t, rhs C D S u x v

def Xw (α : ℝ) (x : ℝ → Vec n) (t : ℝ) := Real.exp (α*t) • x t
def Vw (α : ℝ) (S : Sched B) (u : Vec n) (x : ℝ → Vec n) (t : ℝ) := Real.exp (α*t) • (hold S u x t - x t)
def Yw (α : ℝ) (C D : Mat n) (S : Sched B) (u : Vec n) (x : ℝ → Vec n) (t : ℝ) := Real.exp (α*t) • rhs C D S u x t

def startVec (α : ℝ) (S : Sched B) (u : Vec n) (x : ℝ → Vec n) (t : ℝ) : Vec n := fun j =>
  if t < (S j.1).a 0 then Real.exp (α*t)*(u j-x t j) else 0

def euc (x : Vec n) : ℝ := Real.sqrt (∑ j, x j ^ 2)
def quad {ι : Type*} [Fintype ι] (P : Matrix ι ι ℝ) (x : ι → ℝ) := x ⬝ᵥ (P *ᵥ x)
def bquad (R : Weights n) (v : Vec n) := ∑ i, quad (R i) (fun j => v ⟨i,j⟩)
def gquad (R : Weights n) (γ : Fin m → ℝ) (v : Vec n) := ∑ i, γ i ^ 2 * quad (R i) (fun j => v ⟨i,j⟩)
def flowV (P : Mat n) (α : ℝ) (X Y : Vec n) := 2 * (X ⬝ᵥ (P *ᵥ (α • X + Y)))
def lmi (C D P : Mat n) (R : Weights n) (γ : Fin m → ℝ) (α : ℝ) :=
  let F := C + α • (1 : Mat n)
  let Y := Matrix.fromCols C D
  Matrix.fromBlocks (Fᵀ*P+P*F) (P*D) (Dᵀ*P) (-Matrix.blockDiagonal' R) +
    Yᵀ * Matrix.blockDiagonal' (fun i => (γ i ^ 2) • R i) * Y

def StateBound (C D : Mat n) (B : Budget m) (α : ℝ) :=
  ∃ L : ℝ, 0<L ∧ ∀ S : Sched B, Legal B S → ∀ (x0 u : Vec n) (x : ℝ → Vec n),
    Sol C D S x0 u x → ∀ t, 0≤t → euc (x t) ≤ L * Real.exp (-α*t) * max (euc x0) (euc u)

end JFID.CL
