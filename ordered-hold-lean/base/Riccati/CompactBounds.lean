import Riccati.Model
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open Set MeasureTheory Filter
open scoped Topology Interval
noncomputable section
namespace JFIC
namespace CompactAux
open JFIWeighted

/-- The primitive with the moving exponential prefactor removed. -/
def weight (h α : ℝ) (f : ℝ → ℝ) (t : ℝ) := Real.exp (-(α*t)) * JFI.per h f t

def prim (h α : ℝ) (f : ℝ → ℝ) (L : ℝ) := ∫ t in 0..L, weight h α f t

variable {h d α : ℝ} {f : ℝ → ℝ}

theorem reflected_mem (hh : 0 < h) (t : ℝ) : h - JFI.phase h t ∈ Icc 0 h :=
  ⟨sub_nonneg.mpr (JFI.phase_mem hh t).2.le, sub_le_self _ (JFI.phase_mem hh t).1⟩

theorem weight_bound (hh : 0 < h) (ha : 0 ≤ α) (hf : Good h f) (hn : f h = 1)
    {t : ℝ} (ht : 0 ≤ t) : ‖weight h α f t‖ ≤ 1 := by
  have ht' := reflected_mem hh t
  have hper : JFI.per h f t ≤ 1 := hn ▸ hf.mono ht' ⟨hh.le, le_rfl⟩ ht'.2
  rw [weight, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (per_nonneg hh hf _))]
  exact mul_le_one₀ (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ha ht)))
    (per_nonneg hh hf _) hper

theorem weight_int (hh : 0 < h) (hf : Good h f) (a b : ℝ) :
    IntervalIntegrable (weight h α f) volume a b :=
  (JFI.per_intervalIntegrable hh hf.cont a b).continuousOn_mul (by fun_prop)

private theorem integral_bound (hh : 0 < h) (ha : 0 ≤ α) (hf : Good h f) (hn : f h = 1)
    {a b : ℝ} (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) :
    ‖∫ t in a..b, weight h α f t‖ ≤ |b-a| := by
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const (C := 1) (a := a) (b := b)
    (fun t ht => weight_bound hh ha hf hn ((le_min ha0 hb0).trans ht.1.le))

theorem prim_bound (hh : 0 < h) (ha : 0 ≤ α) (hf : Good h f) (hn : f h = 1)
    {L : ℝ} (hL : 0 ≤ L) : |prim h α f L| ≤ L := by
  simpa [Real.norm_eq_abs, prim, abs_of_nonneg hL] using integral_bound hh ha hf hn le_rfl hL

theorem prim_lipschitz (hh : 0 < h) (hd : 0 ≤ d) (ha : 0 ≤ α) (hf : Good h f) (hn : f h = 1) :
    LipschitzWith 1 (fun x : Icc 0 h => prim h α f (d+x)) := by
  apply LipschitzWith.mk_one
  intro x y
  have hi := intervalIntegral.integral_add_adjacent_intervals
    (weight_int (α := α) hh hf 0 (d+y)) (weight_int hh hf (d+y) (d+x))
  have he : prim h α f (d+x) - prim h α f (d+y) = ∫ t in (d+y)..(d+x), weight h α f t := by
    unfold prim
    linarith
  change |prim h α f (d+x) - prim h α f (d+y)| ≤ |(x:ℝ)-y|
  rw [he]
  simpa [Real.norm_eq_abs] using integral_bound hh ha hf hn (add_nonneg hd y.2.1) (add_nonneg hd x.2.1)

theorem prim_limit (hh : 0 < h) (ha : 0 ≤ α) {F : ℕ → ℝ → ℝ}
    (hg : ∀ i, Good h (F i)) (hn : ∀ i, F i h = 1)
    (hc : ∀ x ∈ Icc 0 h, Tendsto (fun i => F i x) atTop (𝓝 (f x)))
    {L : ℝ} (hL : 0 ≤ L) : Tendsto (fun i => prim h α (F i) L) atTop (𝓝 (prim h α f L)) := by
  apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
  · exact .of_forall fun i => (intervalIntegrable_iff.mp (weight_int hh (hg i) 0 L)).aestronglyMeasurable
  · exact .of_forall fun i => .of_forall fun t ht => weight_bound hh ha (hg i) (hn i)
      ((le_min le_rfl hL).trans ht.1.le)
  · exact intervalIntegrable_const
  · exact .of_forall fun t _ => tendsto_const_nhds.mul (hc _ (reflected_mem hh t))

end CompactAux
end JFIC
