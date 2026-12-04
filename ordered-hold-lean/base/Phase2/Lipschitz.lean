import Phase2.Model

open Set MeasureTheory
noncomputable section
namespace JFI180

/-- At a delivery the selected source is causal; before the first delivery the
    two held values coincide, regardless of the common initial offset. -/
private theorem held_diff_le {h δ : ℝ} (S : JFI.Schedule h δ) (u : ℝ)
    (f g : ℝ → ℝ) {t M : ℝ} (hM : 0 ≤ M)
    (hist : ∀ s ∈ Icc 0 t, |f s - g s| ≤ M) :
    |held S u f t - held S u g t| ≤ M := by
  by_cases ha : S.a 0 ≤ t
  · simp only [held, dif_pos ha]
    let k := (S.holding_exists ha).exists.choose
    have htime : t ∈ Ico (S.a k) (S.a (k+1)) := (S.holding_exists ha).exists.choose_spec
    exact hist (S.s k) ⟨S.s0.trans (S.inc.monotone (Nat.zero_le k)), (S.after k).trans htime.1⟩
  · simpa [held, ha] using hM

/-- Weighted history bound, with the two channel samples allowed to come from
    different times. The product norm is the maximum of the component norms. -/
theorem rhs_diff_bound (S : Timing) (u : State) (x y : Path) {t B : ℝ}
    (ht : 0 ≤ t) (hB : 0 ≤ B)
    (hist : ∀ s ∈ Icc 0 t, ‖x s-y s‖ ≤ Real.exp (24*s)*B) :
    ‖rhs S u x t-rhs S u y t‖ ≤ 12*Real.exp (24*t)*B := by
  let M := Real.exp (24*t)*B
  have hM : 0 ≤ M := mul_nonneg (Real.exp_pos _).le hB
  have coords (s : ℝ) (hs : s ∈ Icc 0 t) :
      |(x s).1-(y s).1| ≤ M ∧ |(x s).2-(y s).2| ≤ M := by
    apply max_le_iff.mp
    exact (hist s hs).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith [hs.2])) hB)
  obtain ⟨c₁,c₂⟩ := coords t ⟨ht,le_rfl⟩
  have a₁ : |(heldPair S u x t).1 - (heldPair S u y t).1| ≤ M :=
    held_diff_le S.one u.1 _ _ hM (fun s hs => (coords s hs).1)
  have a₂ : |(heldPair S u x t).2 - (heldPair S u y t).2| ≤ M :=
    held_diff_le S.two u.2 _ _ hM (fun s hs => (coords s hs).2)
  rw [mul_assoc]
  change max |(-2*(x t).1-(x t).2-(heldPair S u x t).1)-(-2*(y t).1-(y t).2-(heldPair S u y t).1)|
    |((14/5)*(x t).1+4*(x t).2-(23/5)*(heldPair S u x t).2)-((14/5)*(y t).1+4*(y t).2-(23/5)*(heldPair S u y t).2)| ≤ 12*M
  rw [max_le_iff, abs_le, abs_le]
  obtain ⟨_,_⟩ := abs_le.mp c₁
  obtain ⟨_,_⟩ := abs_le.mp c₂
  obtain ⟨_,_⟩ := abs_le.mp a₁
  obtain ⟨_,_⟩ := abs_le.mp a₂
  constructor <;> constructor <;> linarith

private theorem held_zero_le {h δ : ℝ} (S : JFI.Schedule h δ) (v t : ℝ) :
    |held S v (fun _ => 0) t| ≤ |v| := by
  by_cases ha : S.a 0 ≤ t <;> simp [held, ha]

theorem rhs_zero_bound (S : Timing) (u : State) (t : ℝ) :
    ‖rhs S u (fun _ => 0) t‖ ≤ 5*‖u‖ := by
  let z : Path := fun _ => 0
  have h₁ : |(heldPair S u z t).1| ≤ ‖u‖ := (held_zero_le S.one u.1 t).trans (le_max_left _ _)
  have h₂ : |(heldPair S u z t).2| ≤ ‖u‖ := (held_zero_le S.two u.2 t).trans (le_max_right _ _)
  change max |(-2*0-0-(heldPair S u z t).1)| |((14/5)*0+4*0-(23/5)*(heldPair S u z t).2)| ≤ 5*‖u‖
  obtain ⟨_,_⟩ := abs_le.mp h₁
  obtain ⟨_,_⟩ := abs_le.mp h₂
  rw [max_le_iff, abs_le, abs_le]
  constructor <;> constructor <;> linarith [norm_nonneg u]

theorem kernel_bound {t B : ℝ} (ht : 0 ≤ t) (hB : 0 ≤ B) :
    (∫ s in 0..t, 12*Real.exp (24*s)*B) ≤ (1/2)*Real.exp (24*t)*B := by
  let F (s : ℝ) := (1/2)*Real.exp (24*s)*B
  have hd (s : ℝ) : HasDerivAt F (12*Real.exp (24*s)*B) s := by
    have hh := ((((hasDerivAt_id s).const_mul 24).exp).const_mul (1/2)).mul_const B
    rw [show 12 * Real.exp (24*s)*B = (1/2)*(Real.exp (24*s)*(24*1))*B by ring]
    exact hh
  have hcont : Continuous (fun s : ℝ => 12*Real.exp (24*s)*B) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht (fun s _ => (hd s).continuousAt.continuousWithinAt)
    (fun s _ => hd s) (hcont.intervalIntegrable ..)]
  have h0 : 0 ≤ F 0 := by dsimp [F]; positivity
  exact sub_le_self _ h0

end JFI180
