import Phase2.Protocol
import Phase2.WellPosed
import Phase2.PhysicalODE
import Phase2.Integrate
import Phase2.Startup
import Phase2.Decay
import Phase2.Exclusion
import Phase2.MatrixForm

open Set MeasureTheory
noncomputable section
namespace JFI180

/-- The first-stage exact gain, not the rational outer used to check a matrix. -/
def exactGain (h : ℝ) (hh : 0 < h) : ℝ := h/(2*JFI.sharpRoot h d hh (by norm_num))

private theorem exact_le_of_gain {h C : ℝ} (hh : 0 < h)
    (hg : JFI.IsGain (JFI.uniform h d hh (by norm_num)) C) : exactGain h hh ≤ C :=
  (JFI.two_sided hh (by norm_num) (JFI.sharpRoot_spec hh (by norm_num))).2 C hg

private theorem exact_pos (h : ℝ) (hh : 0 < h) : 0 < exactGain h hh :=
  div_pos hh (mul_pos (by norm_num) (JFI.sharpRoot_spec hh (by norm_num : 0 ≤ d)).1.1)

theorem sharp_matrix : MatrixCert (exactGain h1 (by norm_num)) (exactGain h2 (by norm_num)) := by
  apply (matrixCert_iff _ _).mpr
  apply staticCert_mono staticCert_g
  · apply pow_le_pow_left₀ (exact_pos _ (by norm_num)).le
    exact (exact_le_of_gain (by norm_num) (gain_one _)).trans (by norm_num [g1])
  · apply pow_le_pow_left₀ (exact_pos _ (by norm_num)).le
    exact (exact_le_of_gain (by norm_num) (gain_two _)).trans (by norm_num [g2])

theorem no_split_matrix : ¬MatrixCert (split h1 d) (split h2 d) := fun h =>
  split_impossible (matrixCert_to_static h)

/-- One schedule-independent Euclidean estimate for arbitrary state AND initial hold. -/
theorem uniform_decay : ∃ M : ℝ, 0 < M ∧ ∀ S : Timing, S.Legal → ∀ (x0 u : State) (x : Path),
    Solution S x0 u x → ∀ t : ℝ, 0 ≤ t →
      euclid (x t) ≤ M * Real.exp (-(rate*t)) * max (euclid x0) (euclid u) := by
  obtain ⟨B,hB,hstartup⟩ := startup_cost
  refine ⟨Real.sqrt (40+B),Real.sqrt_pos.mpr (by linarith),?_⟩
  intro S hS x0 u x hx t ht
  apply decay_of_storage hB.le
  have sources := hstartup S hS x0 u x hx t ht
  have balance := energy_before_startcost S x0 u x hx ht
  linarith only [balance,sources]

/-- Single acceptance theorem. For (101), h₁=3/5, h₂=9/50, d₁=d₂=3/40 s,
    the true closed loop is uniformly exponentially stable on the original timings,
    while (70) with the split gains cannot have a certificate. Also gives feasibility
    for exactly the same matrix test with the sharp gains. -/
theorem separation180 :
    (∃ M : ℝ, 0 < M ∧ ∀ S : Timing, S.Legal → ∀ x0 u : State,
      (∃ x : Path, PhysicalSolution S x0 u x ∧
        ∀ y : Path, PhysicalSolution S x0 u y → EqOn y x (Ici 0)) ∧
      (∀ x : Path, PhysicalSolution S x0 u x → ∀ t : ℝ, 0 ≤ t →
        euclid (x t) ≤ M * Real.exp (-(1/10000:ℝ)*t) * max (euclid x0) (euclid u))) ∧
    MatrixCert (exactGain h1 (by norm_num)) (exactGain h2 (by norm_num)) ∧
    ¬MatrixCert (split h1 d) (split h2 d) := by
  refine ⟨?_,sharp_matrix,no_split_matrix⟩
  obtain ⟨M,hM,hest⟩ := uniform_decay
  refine ⟨M,hM,?_⟩
  intro S hS x0 u
  obtain ⟨x,hx,hu⟩ := wellposed S x0 u
  refine ⟨⟨x,(physical_iff S x0 u x).mpr hx,fun y hy => hu y ((physical_iff _ _ _ _).mp hy)⟩,?_⟩
  intro y hy t ht
  simpa only [neg_mul] using hest S hS x0 u y ((physical_iff _ _ _ _).mp hy) t ht

end JFI180
