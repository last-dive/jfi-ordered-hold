import WeightedAB.Raw
import WeightedAB.Coarse

/-! # Whole-line realization of the weighted physical integral

The L² lift and energy comparison adapt the argument in phase I's `JFI/Operator.lean`.
The coarse gain witnesses boundedness; it does not prescribe the operator norm.
-/

open Set MeasureTheory Filter
open scoped ENNReal Topology
noncomputable section
namespace JFIWeighted

variable {h d α c : ℝ}

private theorem raw_memLp (S : JFI.Schedule h d) (hc : WGain α S c)
    {f : ℝ → ℝ} (hf : MemLp f 2 volume) : MemLp (raw α S f) 2 volume :=
  ⟨raw_aesm α S hf.1, ((JFI.energy_bound_iff _ _ _).mp (hc.2 _ hf)).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.2)⟩

private def wholeLinear (S : JFI.Schedule h d) (hc : WGain α S c) :
    JFI.SignalL2 →ₗ[ℝ] JFI.SignalL2 where
  toFun f := (raw_memLp S hc (Lp.memLp f)).toLp (raw α S f)
  map_add' f g := by
    apply Lp.ext
    apply (MemLp.coeFn_toLp _).trans
    rw [raw_congr α S (Lp.coeFn_add f g), raw_add α S (Lp.memLp f) (Lp.memLp g)]
    exact ((Lp.coeFn_add _ _).trans ((MemLp.coeFn_toLp _).add (MemLp.coeFn_toLp _))).symm
  map_smul' r f := by
    apply Lp.ext
    apply (MemLp.coeFn_toLp _).trans
    rw [raw_congr α S (Lp.coeFn_smul r f), raw_smul α S]
    exact ((Lp.coeFn_smul r _).trans ((MemLp.coeFn_toLp _).const_smul r)).symm

private theorem norm_le_iff_energy (x y : JFI.SignalL2) {g : ℝ → ℝ}
    (hy : ⇑y =ᵐ[volume] g) {C : ℝ} (hC : 0 ≤ C) :
    ‖y‖ ≤ C * ‖x‖ ↔ JFI.energy g ≤ ENNReal.ofReal C ^ 2 * JFI.energy x := by
  rw [JFI.energy_bound_iff, ← ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC (norm_nonneg x)),
    ENNReal.ofReal_mul hC, ofReal_norm, ofReal_norm, Lp.enorm_def x, Lp.enorm_def y,
    eLpNorm_congr_ae hy]

/-- Positive-sign operator on whole-line L², induced by the actual weighted window integral. -/
def wholeLink (hh : 0 < h) (hd : 0 ≤ d) (ha : 0 ≤ α) (S : JFI.Schedule h d) :
    JFI.SignalL2 →L[ℝ] JFI.SignalL2 :=
  let hc := (exists_gain hh hd ha S).choose_spec
  (wholeLinear S hc).mkContinuous _ fun x =>
    (norm_le_iff_energy x _ ((raw_memLp S hc (Lp.memLp x)).coeFn_toLp) hc.1).mpr (hc.2 x (Lp.memLp x))

theorem wholeLink_ae (hh : 0 < h) (hd : 0 ≤ d) (ha : 0 ≤ α) (S : JFI.Schedule h d)
    (f : JFI.SignalL2) : ⇑(wholeLink hh hd ha S f) =ᵐ[volume] raw α S f :=
  (raw_memLp S (exists_gain hh hd ha S).choose_spec (Lp.memLp f)).coeFn_toLp

/-- A nonnegative constant bounds the actual operator norm exactly when it bounds all
physical energies, including those of arbitrary representatives of L² inputs. -/
theorem whole_norm_le_iff (hh : 0 < h) (hd : 0 ≤ d) (ha : 0 ≤ α) (S : JFI.Schedule h d)
    {C : ℝ} (hC : 0 ≤ C) : ‖wholeLink hh hd ha S‖ ≤ C ↔ WGain α S C := by
  constructor
  · intro hb
    refine ⟨hC, fun f hf => ?_⟩
    let x : JFI.SignalL2 := hf.toLp f
    have hx : ⇑x =ᵐ[volume] f := hf.coeFn_toLp
    have he := (norm_le_iff_energy x _ (wholeLink_ae hh hd ha S x) hC).mp
      ((wholeLink hh hd ha S).le_of_opNorm_le hb x)
    rwa [raw_congr α S hx, JFI.energy_eq_eLpNorm_sq (⇑x), eLpNorm_congr_ae hx,
      ← JFI.energy_eq_eLpNorm_sq] at he
  · intro hb
    exact (wholeLink hh hd ha S).opNorm_le_bound hC fun x =>
      (norm_le_iff_energy x _ (wholeLink_ae hh hd ha S x) hC).mpr (hb.2 x (Lp.memLp x))

end JFIWeighted
