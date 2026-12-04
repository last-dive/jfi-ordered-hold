import Named.ClosedModel

open Set Matrix
open scoped Matrix
noncomputable section
namespace JFID.CL
variable {m : ℕ} {n : Fin m → ℕ} {B : Budget m}

/-- Sup norm on the flattened coordinates; each coordinate can look back to
its own sample time. Before its first delivery the common held input cancels. -/
theorem hold_sub_norm_le (S : Sched B) (u : Vec n) (x y : ℝ → Vec n) {t M : ℝ}
    (hM : 0 ≤ M) (hist : ∀ s ∈ Icc 0 t, ‖x s - y s‖ ≤ M) :
    ‖hold S u x t - hold S u y t‖ ≤ M := by
  apply (pi_norm_le_iff_of_nonneg hM).mpr
  intro j
  by_cases ha : (S j.1).a 0 ≤ t
  · let A := S j.1
    let k := (A.holding_exists ha).exists.choose
    have htime : t ∈ Ico (A.a k) (A.a (k+1)) := (A.holding_exists ha).exists.choose_spec
    have hs : A.s k ∈ Icc 0 t :=
      ⟨A.s0.trans (A.inc.monotone (Nat.zero_le k)), (A.after k).trans htime.1⟩
    simpa only [Pi.sub_apply, hold, dif_pos ha] using
      (norm_le_pi_norm (x (A.s k) - y (A.s k)) j).trans (hist _ hs)
  · simpa only [Pi.sub_apply, hold, dif_neg ha, sub_self, norm_zero] using hM

private def matCL (C : Mat n) : Vec n →L[ℝ] Vec n :=
  LinearMap.toContinuousLinearMap C.mulVecLin

def fieldLip (C D : Mat n) : ℝ := ‖matCL C‖ + 2 * ‖matCL D‖

theorem fieldLip_nonneg (C D : Mat n) : 0 ≤ fieldLip C D := by unfold fieldLip; positivity

theorem rhs_sub_norm_le (C D : Mat n) (S : Sched B) (u : Vec n) (x y : ℝ → Vec n)
    {t M : ℝ} (ht : 0 ≤ t) (hM : 0 ≤ M) (hist : ∀ s ∈ Icc 0 t, ‖x s - y s‖ ≤ M) :
    ‖rhs C D S u x t - rhs C D S u y t‖ ≤ fieldLip C D * M := by
  let A := matCL C
  let G := matCL D
  let hx := hold S u x t
  let hy := hold S u y t
  have hp := hist t (right_mem_Icc.mpr ht)
  have hq : ‖hx - hy‖ ≤ M := hold_sub_norm_le S u x y hM hist
  have herr : ‖(hx - x t) - (hy - y t)‖ ≤ M + M := by
    rw [show (hx - x t) - (hy - y t) = (hx - hy) - (x t - y t) by abel]
    exact (norm_sub_le ..).trans (add_le_add hq hp)
  change ‖(A (x t) + G (hx - x t)) - (A (y t) + G (hy - y t))‖ ≤ _
  rw [add_sub_add_comm, ← map_sub, ← map_sub]
  calc
    _ ≤ ‖A (x t - y t)‖ + ‖G ((hx - x t) - (hy - y t))‖ := norm_add_le ..
    _ ≤ ‖A‖ * M + ‖G‖ * (M + M) := add_le_add
      ((A.le_opNorm _).trans (mul_le_mul_of_nonneg_left hp (norm_nonneg _)))
      ((G.le_opNorm _).trans (mul_le_mul_of_nonneg_left herr (norm_nonneg _)))
    _ = _ := by change _ = (‖A‖ + 2 * ‖G‖)*M; ring

end JFID.CL
