import Named.BlocksAlgebra

noncomputable section
open Set MeasureTheory Matrix
namespace JFID.CL

variable {m : ℕ} {n : Fin m → ℕ} {B : Budget m} {C D : Mat n} {S : Sched B}
  {x0 u : Vec n} {x : ℝ → Vec n} {T α : ℝ}

/-- Subtract the two true-time solution equations, then project the displacement
through an arbitrary row in the block served by this packet. -/
theorem blockRow_sample_sub (hsol : Sol C D S x0 u x)
    (hint : IntervalIntegrable (rhs C D S u x) volume 0 T)
    (i : Fin m) (r : Fin (n i) → ℝ) {k : ℕ} {t : ℝ}
    (hk : t ∈ Ico ((S i).a k) ((S i).a (k+1))) (ht : t ≤ T) :
    blockRow i r (x ((S i).s k)) - blockRow i r (x t) =
      -(S i).output (fun v => blockRow i r (rhs C D S u x v)) t := by
  have hs : 0 ≤ (S i).s k := (S i).s0.trans ((S i).inc.monotone (Nat.zero_le _))
  have hst : (S i).s k ≤ t := ((S i).after k).trans hk.1
  have ht0 := hs.trans hst
  have hT := ht0.trans ht
  have small {s : ℝ} (hs' : 0 ≤ s) (hsT : s ≤ T) : IntervalIntegrable (rhs C D S u x) volume 0 s := by
    apply hint.mono_set
    rw [uIcc_of_le hs', uIcc_of_le hT]
    exact Icc_subset_Icc_right hsT
  have i0 := small hs (hst.trans ht)
  have ist := i0.symm.trans (small ht0 ht)
  have disp : x ((S i).s k) - x t = -(∫ v in (S i).s k..t, rhs C D S u x v) := by
    rw [hsol.2 _ hs, hsol.2 _ ht0, ← intervalIntegral.integral_add_adjacent_intervals i0 ist]
    abel
  rw [← map_sub, disp, map_neg, JFI.Schedule.output, (S i).window_holding k hk,
    ← intervalIntegral.integral_of_le hst, (blockRow i r).intervalIntegral_comp_comm ist]

/-- No cross term: every coordinate in this row is in startup, or none is. -/
theorem blockRow_square_split (hsol : Sol C D S x0 u x)
    (hint : IntervalIntegrable (rhs C D S u x) volume 0 T)
    (α : ℝ) (i : Fin m) (r : Fin (n i) → ℝ) {t : ℝ} (ht : t ≤ T) :
    (blockRow i r (Vw α S u x t))^2 =
      (Real.exp (α*t) * (S i).output (fun v => blockRow i r (rhs C D S u x v)) t)^2 +
      (blockRow i r (startVec α S u x t))^2 := by
  by_cases h : (S i).a 0 ≤ t
  · let k := ((S i).holding_exists h).exists.choose
    have hk : t ∈ Ico ((S i).a k) ((S i).a (k+1)) := ((S i).holding_exists h).exists.choose_spec
    have held : blockRow i r (hold S u x t) = blockRow i r (x ((S i).s k)) := by
      simp only [blockRow_apply, hold, dif_pos h, k]
    have start : blockRow i r (startVec α S u x t) = 0 := by
      simp [blockRow_apply, startVec, not_lt.mpr h]
    rw [Vw, map_smul, map_sub, held, blockRow_sample_sub hsol hint i r hk ht, start]
    simp
  · have hb := lt_of_not_ge h
    have same : blockRow i r (Vw α S u x t) = blockRow i r (startVec α S u x t) := by
      simp [blockRow_apply, Vw, hold, startVec, h, hb, Finset.mul_sum, mul_left_comm]
    rw [same, JFI.Schedule.output, (S i).window_before hb]
    simp

/-- Apply an arbitrary exact physical scalar port estimate to one row. All
regularity hypotheses here are on this finite interval only. -/
theorem blockRow_hard_of_port (hsol : Sol C D S x0 u x) (hT : 0 ≤ T)
    (hint : IntervalIntegrable (rhs C D S u x) volume 0 T)
    (i : Fin m) (r : Fin (n i) → ℝ) (γ : ℝ)
    (hv : ∀ j, MemLp (fun t => Vw α S u x t j) 2 (volume.restrict (Icc 0 T)))
    (hs : ∀ j, MemLp (fun t => startVec α S u x t j) 2 (volume.restrict (Icc 0 T)))
    (hp : (∫ t in 0..T, (Real.exp (α*t) * (S i).output (fun s => blockRow i r (rhs C D S u x s)) t)^2)
      ≤ γ^2 * ∫ t in 0..T, (Real.exp (α*t) * blockRow i r (rhs C D S u x t))^2) :
    (∫ t in 0..T, (blockRow i r (Vw α S u x t))^2) ≤
      γ^2 * (∫ t in 0..T, (blockRow i r (Yw α C D S u x t))^2) +
      ∫ t in 0..T, (blockRow i r (startVec α S u x t))^2 := by
  have eq : (∫ t in 0..T, (Real.exp (α*t) * (S i).output (fun s => blockRow i r (rhs C D S u x s)) t)^2) =
      (∫ t in 0..T, (blockRow i r (Vw α S u x t))^2) -
      (∫ t in 0..T, (blockRow i r (startVec α S u x t))^2) := by
    rw [← intervalIntegral.integral_sub (blockRow_sq_int hT i r hv) (blockRow_sq_int hT i r hs)]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hT]
    intro t ht
    have e := blockRow_square_split hsol hint α i r ht.2
    dsimp only
    linarith
  rw [eq] at hp
  simpa only [Yw, map_smul, smul_eq_mul] using sub_le_iff_le_add.mp hp

end JFID.CL
