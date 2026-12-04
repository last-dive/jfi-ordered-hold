import WeightedAB.Prefix

open Set MeasureTheory Filter
open scoped ENNReal Topology
noncomputable section
namespace JFIWeighted

variable {h d α : ℝ} {φ : ℝ → ℝ}

/-! Apply the unweighted full-cell packing inductions of `JFI.Packing` to
*every* prefix, before multiplying by the exponential kernel. For columns
use distance to the right boundary as the prefix coordinate. -/
private theorem row_prefix (G : JFI.Grid h) (hh : 0 < h) (hf : Good h φ)
    (x t : ℝ) (ht : G.left x ≤ t) :
    IntervalIntegrable (G.iWeight φ) volume (G.left x) t ∧
    (∫ z in G.left x..t, G.iWeight φ z) ≤ JFI.prim h φ (t-G.left x) :=
  JFI.packed_prefix G hf.cont hf.mono (JFI.prim h φ)
    (fun hL hw => JFI.tail_incr hh hf.cont hf.mono hL hw) (fun hs => JFI.prim_short hh hs)
    t (G.cell x) ((G.le_cell_iff _ _).mpr ht)

private theorem col_suffix (G : JFI.Grid h) (hh : 0 < h) (hf : Good h φ)
    (v t : ℝ) (ht : t < G.right v) :
    IntervalIntegrable (G.oWeight φ) volume t (G.right v) ∧
    (∫ z in t..G.right v, G.oWeight φ z) ≤ JFI.prim h φ (G.right v-t) :=
  JFI.packed_suffix G hf.cont hf.mono (JFI.prim h φ)
    (fun hL hw => JFI.tail_incr hh hf.cont hf.mono hL hw) (fun hs => JFI.prim_short hh hs)
    t (G.cell v) ((G.cell_le_iff _ _).mpr ht)

-- Integrability alone does not need the sign of α. Keep the common packing API.
set_option linter.unusedVariables false in
theorem packed_row_int (G : JFI.Grid h) (hh : 0<h) (hd : 0≤d) (ha : 0≤α)
    (hf : Good h φ) (x : ℝ) :
    IntervalIntegrable (fun v => Real.exp (α*(x+d-v))*G.iWeight φ v) volume (G.left x) (x+d) :=
  (row_prefix G hh hf x _ ((G.here x).1.trans (le_add_of_nonneg_right hd))).1.continuousOn_mul
    (by fun_prop)

set_option linter.unusedVariables false in
theorem packed_col_int (G : JFI.Grid h) (hh : 0<h) (hd : 0≤d) (ha : 0≤α)
    (hf : Good h φ) (v : ℝ) :
    IntervalIntegrable (fun x => Real.exp (α*(x+d-v))*G.oWeight φ x) volume (v-d) (G.right v) :=
  (col_suffix G hh hf v _ ((sub_le_self v hd).trans_lt (G.here v).2)).1.continuousOn_mul
    (by fun_prop)

/-- Physical row packing, with exponential anchored at its upper endpoint. -/
theorem packed_row (G : JFI.Grid h) (hh : 0<h) (hd : 0≤d) (ha : 0≤α)
    (hf : Good h φ) (x : ℝ) :
    (∫ v in G.left x..x+d, Real.exp (α*(x+d-v))*G.iWeight φ v) ≤ cell h d α φ (x-G.left x) := by
  let a := G.left x
  let b := x+d
  let L := b-a
  have hab : a ≤ b := (G.here x).1.trans (le_add_of_nonneg_right hd)
  have hi : IntervalIntegrable (fun s => G.iWeight φ (s+a)) volume 0 L := by
    simpa only [L, a, sub_self] using (row_prefix G hh hf x b hab).1.comp_add_right a
  have pre (u : ℝ) (hu : u ∈ Icc 0 L) :
      (∫ s in 0..u, G.iWeight φ (s+a)) ≤ ∫ s in 0..u, JFI.per h φ s := by
    rw [intervalIntegral.integral_comp_add_right, zero_add]
    simpa only [a, add_sub_cancel_right, JFI.prim] using
      (row_prefix G hh hf x (u+a) (le_add_of_nonneg_left hu.1)).2
  have H := prefix_to_exp (sub_nonneg.mpr hab) ha hi (JFI.per_intervalIntegrable hh hf.cont 0 L) pre
  have eq : (∫ s in 0..L, Real.exp (α*(L-s))*G.iWeight φ (s+a)) =
      ∫ v in a..b, Real.exp (α*(b-v))*G.iWeight φ v := by
    have e (s : ℝ) : L-s = b-(s+a) := by dsimp [L]; ring
    simp_rw [e]
    simpa only [zero_add, L, sub_add_cancel] using intervalIntegral.integral_comp_add_right
      (a := 0) (b := L) (fun v => Real.exp (α*(b-v))*G.iWeight φ v) a
  rw [eq] at H
  change _ ≤ wprim h α φ (d+(x-G.left x))
  rw [show d+(x-G.left x) = L by dsimp [L, b, a]; ring]
  exact H

/-- Transposed packing, with physical coordinate reflected about `G.right v`. -/
theorem packed_col (G : JFI.Grid h) (hh : 0<h) (hd : 0≤d) (ha : 0≤α)
    (hf : Good h φ) (v : ℝ) :
    (∫ x in v-d..G.right v, Real.exp (α*(x+d-v))*G.oWeight φ x) ≤ cell h d α φ (G.right v-v) := by
  let b := G.right v
  let a := v-d
  let L := b-a
  have hab : a < b := (sub_le_self v hd).trans_lt (G.here v).2
  have hi : IntervalIntegrable (fun s => G.oWeight φ (b-s)) volume 0 L := by
    simpa only [L, b, sub_self] using (col_suffix G hh hf v a hab).1.symm.comp_sub_left b
  have pre (u : ℝ) (hu : u ∈ Icc 0 L) :
      (∫ s in 0..u, G.oWeight φ (b-s)) ≤ ∫ s in 0..u, JFI.per h φ s := by
    rcases hu.1.eq_or_lt with e | pos
    · simp [← e]
    rw [intervalIntegral.integral_comp_sub_left, sub_zero]
    simpa only [b, sub_sub_cancel, JFI.prim] using (col_suffix G hh hf v (b-u) (sub_lt_self _ pos)).2
  have H := prefix_to_exp (sub_nonneg.mpr hab.le) ha hi (JFI.per_intervalIntegrable hh hf.cont 0 L) pre
  have eq : (∫ s in 0..L, Real.exp (α*(L-s))*G.oWeight φ (b-s)) =
      ∫ x in a..b, Real.exp (α*(x+d-v))*G.oWeight φ x := by
    have e (s : ℝ) : L-s = (b-s)+d-v := by dsimp [L, a]; ring
    simp_rw [e]
    simpa only [sub_zero, L, sub_sub_cancel] using intervalIntegral.integral_comp_sub_left
      (a := 0) (b := L) (fun x => Real.exp (α*(x+d-v))*G.oWeight φ x) b
  rw [eq] at H
  change _ ≤ wprim h α φ (d+(G.right v-v))
  rw [show d+(G.right v-v) = L by dsimp [L, b, a]; ring]
  exact H

end JFIWeighted
