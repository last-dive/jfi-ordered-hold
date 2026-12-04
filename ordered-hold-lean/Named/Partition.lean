import WeightedAB.Main

open Set Filter
open scoped Topology
noncomputable section
namespace JFID

/-- An arbitrary locally finite partition to the right of the chosen boundary,
written in distances from it. No uniform positive lower bound on widths. -/
structure Partition (h : ℝ) where
  node : ℕ → ℝ
  zero : node 0 = 0
  inc : StrictMono node
  gap : ∀ k, node (k+1) - node k ≤ h
  cofinal : Tendsto node atTop atTop

private def Partition.timing {h : ℝ} (P : Partition h) : JFI.Schedule h 0 where
  s := P.node
  a := P.node
  s0 := P.zero.ge
  inc := P.inc
  gap := P.gap
  unbounded := P.cofinal
  after := fun _ => le_rfl
  deadline := fun _ => by simp
  ordered := P.inc.monotone

def Partition.grid {h : ℝ} (P : Partition h) (hh : 0<h) := P.timing.extension hh

@[simp] theorem Partition.grid_node {h : ℝ} (P : Partition h) (hh : 0<h) (k : ℕ) :
    (P.grid hh).node (k:ℤ) = P.node k := P.timing.ext_node_nat hh k

@[simp] theorem Partition.grid_zero {h : ℝ} (P : Partition h) (hh : 0<h) :
    (P.grid hh).node 0 = 0 := (P.grid_node hh 0).trans P.zero

/-- Actual filled tail on every short cell, not a free comparison function. -/
def Partition.fill {h : ℝ} (P : Partition h) (hh : 0<h) (F : ℝ → ℝ) (v : ℝ) :=
  F (h+v-(P.grid hh).right v)

theorem Partition.fill_on_cell {h v : ℝ} (P : Partition h) (hh : 0<h) (F : ℝ → ℝ) (k : ℕ)
    (hv : v ∈ Ico (P.node k) (P.node (k+1))) :
    P.fill hh F v = F (h-(P.node (k+1)-P.node k)+(v-P.node k)) := by
  have hs : (P.grid hh).cell v = (k : ℤ) := ((P.grid hh).cell_eq_iff _ _).mpr (by
    simpa only [← Int.natCast_succ, P.grid_node] using hv)
  unfold Partition.fill JFI.Grid.right
  rw [hs, ← Int.natCast_succ, P.grid_node]; congr 1; ring

end JFID
