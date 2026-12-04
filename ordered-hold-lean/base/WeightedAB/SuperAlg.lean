import WeightedAB.Model

open Set MeasureTheory Filter
open scoped ENNReal Topology
noncomputable section
namespace JFIWeighted

private def orbit (K : (ℝ → ℝ) → ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => fun _ => 1
  | n + 1 => K (orbit K n)

/-- The finite polynomial `1 + r K 1 + ⋯ + r^n K^n 1`. -/
private def partialOrbit (r : ℝ) (K : (ℝ → ℝ) → ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => fun _ => 1
  | n + 1 => fun x => partialOrbit r K n x + r^(n+1) * orbit K (n+1) x

private theorem goodScale {h c : ℝ} {f : ℝ → ℝ} (hc : 0 ≤ c) (hf : Good h f) :
    Good h (fun x => c * f x) :=
  ⟨continuousOn_const.mul hf.cont, fun _ hx _ hy hxy =>
    mul_le_mul_of_nonneg_left (hf.mono hx hy hxy) hc, fun x hx => mul_nonneg hc (hf.nn x hx)⟩

private theorem goodPlus {h : ℝ} {f g : ℝ → ℝ} (hf : Good h f) (hg : Good h g) :
    Good h (fun x => f x + g x) :=
  ⟨hf.cont.add hg.cont, fun _ hx _ hy hxy => add_le_add (hf.mono hx hy hxy) (hg.mono hx hy hxy),
    fun x hx => add_nonneg (hf.nn x hx) (hg.nn x hx)⟩

/-- Finite Neumann polynomial on the cone of good profiles. A uniform smoothing bound
converts decay of the norm of the iterates into a pointwise bound on the last term. -/
theorem finite_neumann_super {h b L C : ℝ} (K : (ℝ → ℝ) → ℝ → ℝ)
    (hb : 0 ≤ b) (hl : b < L) (hC : 0 ≤ C)
    (pres : ∀ f, Good h f → Good h (K f))
    (plus : ∀ f g, Good h f → Good h g → ∀ x, K (fun t => f t + g t) x = K f x + K g x)
    (scale : ∀ (c : ℝ) (f : ℝ → ℝ) x, K (fun t => c * f t) x = c * K f x)
    (bound : ∀ f, Good h f → cellNorm h (K f) ≤ b * cellNorm h f)
    (smooth : ∀ f, Good h f → ∀ x ∈ Icc 0 h, K f x ≤ C * cellNorm h f) :
    ∃ φ, Good h φ ∧ (∀ x ∈ Icc 0 h, 1 ≤ φ x) ∧ ∀ x ∈ Icc 0 h, K φ x ≤ L * φ x := by
  have hL := lt_of_le_of_lt hb hl
  let r := L⁻¹
  have hr : 0 ≤ r := inv_nonneg.mpr hL.le
  have hLr : L * r = 1 := mul_inv_cancel₀ hL.ne'
  have oneGood : Good h (fun _ => 1) :=
    ⟨continuousOn_const, fun _ _ _ _ _ => le_rfl, fun _ _ => zero_le_one⟩
  have fGood (n : ℕ) : Good h (orbit K n) := by
    induction n with
    | zero => exact oneGood
    | succ n ih => exact pres _ ih
  have fBound (n : ℕ) : cellNorm h (orbit K n) ≤ b^n * cellNorm h (orbit K 0) := by
    induction n with
    | zero => simp
    | succ n ih =>
      calc cellNorm h (K (orbit K n)) ≤ b * cellNorm h (orbit K n) := bound _ (fGood n)
        _ ≤ b * (b^n * cellNorm h (orbit K 0)) := mul_le_mul_of_nonneg_left ih hb
        _ = b^(n+1) * cellNorm h (orbit K 0) := by ring
  have sGood (n : ℕ) : Good h (partialOrbit r K n) := by
    induction n with
    | zero => exact oneGood
    | succ n ih => exact goodPlus ih (goodScale (pow_nonneg hr _) (fGood (n+1)))
  have sLower (n : ℕ) (x : ℝ) (hx : x ∈ Icc 0 h) : 1 ≤ partialOrbit r K n x := by
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      exact le_add_of_le_of_nonneg ih (mul_nonneg (pow_nonneg hr _) ((fGood (n+1)).nn x hx))
  have telescope (n : ℕ) (x : ℝ) :
      K (partialOrbit r K n) x = L * (partialOrbit r K n x - 1) + r^n * K (orbit K n) x := by
    induction n with
    | zero => simp [partialOrbit, orbit]
    | succ n ih =>
      rw [partialOrbit, plus _ _ (sGood n) (goodScale (pow_nonneg hr _) (fGood (n+1))),
        scale, ih]
      change _ = L * ((partialOrbit r K n x + r^(n+1) * K (orbit K n) x) - 1) + _
      rw [pow_succ]
      linear_combination -r^n * K (orbit K n) x * hLr
  have hratio : b / L < 1 := (div_lt_one hL).mpr hl
  have hdecay : Tendsto (fun n : ℕ => (b / L)^n * (C * cellNorm h (orbit K 0))) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hb hL.le) hratio).mul_const
      (C * cellNorm h (orbit K 0))
  obtain ⟨N, hN⟩ := (hdecay.eventually_lt_const hL).exists
  refine ⟨partialOrbit r K N, sGood N, sLower N, ?_⟩
  intro x hx
  have tail : r^N * K (orbit K N) x ≤ L := by
    calc r^N * K (orbit K N) x ≤ r^N * (C * cellNorm h (orbit K N)) :=
          mul_le_mul_of_nonneg_left (smooth _ (fGood N) x hx) (pow_nonneg hr _)
      _ ≤ r^N * (C * (b^N * cellNorm h (orbit K 0))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (fBound N) hC) (pow_nonneg hr _)
      _ = (b / L)^N * (C * cellNorm h (orbit K 0)) := by rw [div_eq_mul_inv, mul_pow]; dsimp [r]; ring
      _ ≤ L := hN.le
  rw [telescope]
  linarith

end JFIWeighted
