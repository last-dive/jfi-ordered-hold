import WeightedAB.Envelope
import WeightedAB.Packing

open Set MeasureTheory Filter
open scoped ENNReal Topology
noncomputable section
namespace JFIWeighted

/-- A cell supersolution controls the actual exponentially weighted gain of each
physical schedule, using its virtual extension only to majorize the windows. -/
theorem schedule_gain_of_super {h d α c : ℝ} (hh : 0 < h) (hd : 0 ≤ d) (ha : 0 ≤ α)
    (hc : 0 ≤ c) (φ : ℝ → ℝ) (good : Good h φ) (positive : ∀ x ∈ Icc 0 h, 1 ≤ φ x)
    (supersol : ∀ x ∈ Icc 0 h, cell h d α φ x ≤ c * φ x) (S : JFI.Schedule h d) :
    WGain α S c := by
  let G := S.extension hh
  apply schedule_gain_of_packing S G hd hc good.cont (fun x hx => zero_lt_one.trans_le (positive x hx))
    (S.window_subset hh) (packed_row_int G hh hd ha good) (packed_col_int G hh hd ha good)
  · intro x
    exact (packed_row G hh hd ha good x).trans (supersol _ (G.left_dist_mem x))
  · intro v
    exact (packed_col G hh hd ha good v).trans (supersol _ (Ioc_subset_Icc_self (G.right_dist_mem v)))

end JFIWeighted
