import WeightedAB.Model
import JFI.Lower
import JFI.Periodic
import JFI.Window

open Set MeasureTheory Filter
open scoped ENNReal Topology
noncomputable section
namespace JFIWeighted

/-! Finite physical trains. The support and translation arguments below are adapted from
`JFI.Lower.train_memLp` and `JFI.Lower.train_output` (Phase I), without an eigenprofile. -/

/-- Truncation to finitely many cells makes a bounded test template square-integrable. -/
theorem train_mem {h : ℝ} {φ : ℝ → ℝ} (hh : 0 < h) (hf : Good h φ) (n : ℕ) :
    MemLp (JFI.Lower.train h φ n) 2 volume := by
  have harg (t : ℝ) : h - JFI.phase h t ∈ Icc 0 h :=
    ⟨sub_nonneg.mpr (JFI.phase_mem hh t).2.le, sub_le_self _ (JFI.phase_mem hh t).1⟩
  let g (x : ℝ) : Icc 0 h := ⟨_, harg x⟩
  have hm : Measurable g := by
    apply Measurable.subtype_mk
    dsimp [JFI.phase]
    fun_prop
  have hp : Measurable (JFI.per h φ) :=
    (continuousOn_iff_continuous_domRestrict.mp hf.cont).measurable.comp hm
  unfold JFI.Lower.train
  rw [memLp_indicator_iff_restrict measurableSet_Ico]
  apply MemLp.of_bound hp.aestronglyMeasurable (φ h)
  apply Eventually.of_forall
  intro t
  rw [Real.norm_eq_abs, JFI.per, abs_of_nonneg (hf.nn _ (harg t))]
  exact hf.mono (harg t) ⟨hh.le, le_rfl⟩ (harg t).2

-- Positivity of α and goodness of φ are part of the shared test-template API;
-- the translation identity itself is measure-theoretic and does not use them.
set_option linter.unusedVariables false in
/-- Inside the finite train the true weighted window reproduces the full cell action. -/
theorem train_action {h d α : ℝ} {φ : ℝ → ℝ} (hh : 0 < h) (hd : 0 ≤ d) (ha : 0 ≤ α)
    (hf : Good h φ) (n k : ℕ) {x : ℝ} (hx : x ∈ Ico 0 h)
    (hend : x + (h+d+k*h) < h+n*h) :
    raw α (JFI.uniform h d hh hd) (JFI.Lower.train h φ n) (x+(h+d+k*h)) = cell h d α φ x := by
  let S := JFI.uniform h d hh hd
  let s := (k:ℝ)*h+h
  let t := x+(h+d+k*h)
  have ht : t ∈ Ico (S.a k) (S.a (k+1)) := by
    change _ ≤ _ ∧ _ < _
    dsimp [t, S, JFI.uniform]
    push_cast
    constructor <;> linarith [hx.1, hx.2]
  have hs : h ≤ s := le_add_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) hh.le)
  have htt : t = d+x+s := by dsimp [t,s]; ring
  have hst : s ≤ t := by linarith [hx.1]
  let F (v : ℝ) := Real.exp (α*(t-v)) * JFI.per h φ v
  change (∫ v in S.window t, Real.exp (α*(t-v)) * JFI.Lower.train h φ n v) = _
  rw [S.window_holding k ht]
  calc
    _ = ∫ v in Ioc s t, F v := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro v hv
      have hm : v ∈ Ico h (h+n*h) := ⟨hs.trans hv.1.le, hv.2.trans_lt hend⟩
      simp only [JFI.Lower.train, indicator_of_mem hm, F]
    _ = ∫ u in (0:ℝ)..d+x, F (u+s) := by
      rw [intervalIntegral.integral_comp_add_right, zero_add, ← htt,
        intervalIntegral.integral_of_le hst]
    _ = cell h d α φ x := by
      apply intervalIntegral.integral_congr
      intro u _
      have he : JFI.per h φ (u+s) = JFI.per h φ u := by
        rw [show s = ((k+1 : ℕ):ℝ)*h by dsimp [s]; push_cast; ring]
        exact (JFI.per_periodic hh).nat_mul (k+1) u
      dsimp only [F]
      rw [he, show t-(u+s) = d+x-u by rw [htt]; ring]

end JFIWeighted
