import WeightedAB.Train
import WeightedAB.Mass
import WeightedAB.Cell

open Set MeasureTheory Filter
open scoped ENNReal Topology
noncomputable section
namespace JFIWeighted

/-! Finite-train lower test. The block comparison follows the physical startup argument
of Phase I (`JFI.Lower`), replacing its profile equation by the weighted cell action.
The input and output cell masses are compared without cancelling either one. -/

private theorem output_mass_le {h d α : ℝ} {φ : ℝ → ℝ}
    (hh : 0 < h) (hd : 0 ≤ d) (ha : 0 ≤ α) (hf : Good h φ)
    (n m : ℕ) (hm : d ≤ m*h) :
    n * mass h (cell h d α φ) ≤ JFI.energy
      (raw α (JFI.uniform h d hh hd) (JFI.Lower.train h φ (n+m))) := by
  let F := fun t => ‖raw α (JFI.uniform h d hh hd) (JFI.Lower.train h φ (n+m)) t‖ₑ ^ 2
  have hc (k : ℕ) (hk : k < n) :
      (∫⁻ x in Ico 0 h, F (x+(h+d+k*h))) = mass h (cell h d α φ) := by
    apply setLIntegral_congr_fun measurableSet_Ico
    intro x hx
    have hk' : (k:ℝ)+1 ≤ n := by exact_mod_cast Nat.succ_le_of_lt hk
    have he : x+(h+d+k*h) < h+(n+m:ℕ)*h := by
      push_cast
      nlinarith [mul_le_mul_of_nonneg_right hk' hh.le, hx.2]
    exact congrArg (fun y : ℝ => ‖y‖ₑ ^ 2) (train_action hh hd ha hf _ k hx he)
  exact (block hh.le n _ hc).symm.le.trans (setLIntegral_le_lintegral _ F)

/-- A fixed finite tail cannot absorb a strictly positive excess on every cell. -/
private theorem remove_tail {A B : ℝ} (m : ℕ)
    (H : ∀ n : ℕ, (n:ℝ)*A ≤ (n+m)*B) : A ≤ B := by
  by_contra! hlt
  obtain ⟨n, hn⟩ := exists_nat_gt ((m:ℝ)*B / (A-B))
  nlinarith only [(div_lt_iff₀ (sub_pos.mpr hlt)).mp hn, H n]

/-- The actual half-line uniform gain bounds the weighted full-cell action on every
`Good` template, including the zero template. Only finite trains enter `WGain`. -/
theorem uniform_cell_bound {h d α b : ℝ} (hh : 0 < h) (hd : 0 ≤ d) (ha : 0 ≤ α)
    (hb : WGain α (JFI.uniform h d hh hd) b) (φ : ℝ → ℝ) (hf : Good h φ) :
    cellNorm h (cell h d α φ) ≤ b * cellNorm h φ := by
  obtain ⟨m, hm⟩ := exists_nat_gt (d/h)
  have hm' := ((div_lt_iff₀ hh).mp hm).le
  have hA := mass_ne_top hh hf.cont
  have H (n : ℕ) : (n:ℝ)*(mass h (cell h d α φ)).toReal ≤
      (n+m)*(b^2*(mass h φ).toReal) := by
    have he := (output_mass_le hh hd ha hf n m hm').trans
      (hb.2 _ (train_mem hh hf (n+m)))
    rw [train_energy hh] at he
    have hr := ENNReal.toReal_mono (by finiteness) he
    simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_natCast,
      ENNReal.toReal_ofReal hb.1] at hr
    rw [Nat.cast_add] at hr
    linarith only [hr]
  have hsq := remove_tail m H
  rw [mass_norm hh (cell_good hh hd ha hf).cont, mass_norm hh hf.cont, ← mul_pow] at hsq
  exact le_of_sq_le_sq hsq (mul_nonneg hb.1 (Real.sqrt_nonneg _))

end JFIWeighted
