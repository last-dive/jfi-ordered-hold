import JFI.Model

open Set MeasureTheory Filter
noncomputable section
namespace JFI

/-- The basic trigonometric profile with reflected derivative. -/
def wave (t : ℝ) := Real.cos t + Real.sin t

/-- The arc on a segment of length `L`, centered at its midpoint. -/
def piece (L g t : ℝ) := wave ((t-L/2)/g)

theorem continuous_piece (L g : ℝ) : Continuous (piece L g) := by
  unfold piece wave
  fun_prop

theorem wave_hasDerivAt (t : ℝ) : HasDerivAt wave (wave (-t)) t := by
  change HasDerivAt (Real.cos + Real.sin) (Real.cos (-t) + Real.sin (-t)) t
  rw [Real.cos_neg, Real.sin_neg, add_comm (Real.cos t)]
  exact (Real.hasDerivAt_cos t).add (Real.hasDerivAt_sin t)

theorem piece_hasDerivAt (L g t : ℝ) : HasDerivAt (piece L g) (piece L g (L-t) / g) t := by
  have hi := ((hasDerivAt_id t).sub_const (L/2)).div_const g
  have hd := (wave_hasDerivAt ((t-L/2)/g)).comp t hi
  have e : (L-t-L/2)/g = -((t-L/2)/g) := by ring
  change HasDerivAt (fun u => wave ((u-L/2)/g)) (wave ((L-t-L/2)/g) / g) t
  simpa only [e, Function.comp_def, id_eq, mul_one_div] using hd

theorem piece_deriv {L g t : ℝ} (hg : 0 < g) : g * deriv (piece L g) t = piece L g (L-t) := by
  rw [(piece_hasDerivAt L g t).deriv]; field_simp

private theorem wave_shift (t : ℝ) : Real.sin (t + Real.pi/4) = wave t * (Real.sqrt 2 / 2) := by
  rw [Real.sin_add, Real.cos_pi_div_four, Real.sin_pi_div_four, wave]; ring

theorem wave_nonneg {t : ℝ} (hl : -(Real.pi/4) ≤ t) (hr : t ≤ Real.pi/4) : 0 ≤ wave t := by
  have h := Real.sin_nonneg_of_nonneg_of_le_pi (x := t+Real.pi/4) (by linarith)
    (by linarith [Real.pi_pos])
  rw [wave_shift] at h
  exact nonneg_of_mul_nonneg_left h (by positivity)

theorem wave_pos {t : ℝ} (hl : -(Real.pi/4) < t) (hr : t ≤ Real.pi/4) : 0 < wave t := by
  have h := Real.sin_pos_of_pos_of_lt_pi (x := t+Real.pi/4) (by linarith)
    (by linarith [Real.pi_pos])
  rw [wave_shift] at h
  exact pos_of_mul_pos_left h (by positivity)

private theorem piece_angle_hi {L g t : ℝ} (hg : 0 < g) (hθ : L/(2*g) ≤ Real.pi/4)
    (ht : t ≤ L) : (t-L/2)/g ≤ Real.pi/4 := by
  rw [div_mul_eq_div_div] at hθ
  exact (div_le_div_of_nonneg_right (by linarith : t-L/2 ≤ L/2) hg.le).trans hθ

theorem piece_nonneg {L g t : ℝ} (hg : 0 < g) (hθ : L/(2*g) ≤ Real.pi/4)
    (ht : t ∈ Icc 0 L) : 0 ≤ piece L g t := by
  apply wave_nonneg _ (piece_angle_hi hg hθ ht.2)
  calc -(Real.pi/4) ≤ -(L/(2*g)) := neg_le_neg hθ
       _ = (- (L/2))/g := by ring
       _ ≤ (t-L/2)/g := div_le_div_of_nonneg_right (by linarith [ht.1]) hg.le

theorem piece_pos {L g t : ℝ} (hg : 0 < g) (hθ : L/(2*g) ≤ Real.pi/4)
    (ht : t ∈ Ioc 0 L) : 0 < piece L g t := by
  apply wave_pos _ (piece_angle_hi hg hθ ht.2)
  calc -(Real.pi/4) ≤ -(L/(2*g)) := neg_le_neg hθ
       _ = (- (L/2))/g := by ring
       _ < (t-L/2)/g := div_lt_div_of_pos_right (by linarith [ht.1]) hg

theorem piece_mono {L g : ℝ} (hg : 0 < g) (hθ : L/(2*g) ≤ Real.pi/4) :
    MonotoneOn (piece L g) (Icc 0 L) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) (continuous_piece L g).continuousOn
  · exact fun x _ => (piece_hasDerivAt L g x).differentiableAt.differentiableWithinAt
  · intro x hx
    have hx' : x ∈ Icc 0 L := interior_subset hx
    rw [(piece_hasDerivAt L g x).deriv]
    exact div_nonneg (piece_nonneg hg hθ ⟨sub_nonneg.mpr hx'.2, sub_le_self _ hx'.1⟩) hg.le

/-- Tail identity from the reflected derivative. Valid for oriented intervals, so no
    separate range or nondegeneracy assumptions on `x` and `L` are necessary. -/
theorem integral_piece_tail {L g x : ℝ} (hg : 0 < g) :
    (∫ t in L-x..L, piece L g t) = g*(piece L g x-piece L g 0) := by
  have d (t : ℝ) : HasDerivAt (fun u => g * piece L g u) (piece L g (L-t)) t := by
    simpa [mul_div_cancel₀, hg.ne', mul_comm g] using (piece_hasDerivAt L g t).const_mul g
  have cont : Continuous (fun t => piece L g (L-t)) := (continuous_piece L g).comp
    (continuous_const.sub continuous_id)
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := x)
    (fun t _ => d t) (cont.intervalIntegrable _ _)
  rw [intervalIntegral.integral_comp_sub_left, sub_zero] at hi
  rw [hi]; ring

theorem integral_piece {L g : ℝ} (hg : 0 < g) :
    (∫ t in 0..L, piece L g t) = g*(piece L g L-piece L g 0) := by
  simpa only [sub_self] using integral_piece_tail (L := L) (x := L) hg

/-- Translated and normalized tail identity, directly in physical coordinates. -/
theorem integral_piece_tail_div_sub {L g x : ℝ} (hg : 0 < g) (a c : ℝ) :
    (∫ t in a+L-x..a+L, piece L g (t-a) / c) = g*(piece L g x / c-piece L g 0 / c) := by
  rw [intervalIntegral.integral_div, intervalIntegral.integral_comp_sub_right,
    show a+L-x-a = L-x by ring, show a+L-a = L by ring, integral_piece_tail hg]; ring

end JFI
