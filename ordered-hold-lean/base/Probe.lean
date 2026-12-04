import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open Set MeasureTheory
namespace JFIProbe

/-- A source at or before t-d cannot have an index later than the active sample.
    Tied application times are allowed: the upper endpoint of a holding cell is open. -/
theorem deadlineIndex (s a : ℕ → ℝ) (d t : ℝ) (ha : Monotone a)
    (hd : ∀ i, a i ≤ s i + d) (j k : ℕ) (hs : s j ≤ t - d)
    (hk : t ∈ Ico (a k) (a (k+1))) : j ≤ k := by
  by_contra! h
  have h₁ := ha (show k + 1 ≤ j by omega)
  linarith [hk.2, hd j]

private theorem shift_cmp {F : ℝ → ℝ} {h a b L : ℝ}
    (hF : AntitoneOn F (Icc 0 h)) (hL : 0 ≤ L) (ha : 0 ≤ a)
    (hab : a ≤ b) (hb : b + L ≤ h) :
    (∫ t in b..b+L, F t) ≤ ∫ t in a..a+L, F t := by
  have mem {w u : ℝ} (hw : a ≤ w) (hw' : w ≤ b) (hu : u ∈ Icc 0 L) :
      u + w ∈ Icc 0 h := ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have integ {w : ℝ} (hw : a ≤ w) (hw' : w ≤ b) :
      IntervalIntegrable (fun t => F (t+w)) volume 0 L := by
    apply AntitoneOn.intervalIntegrable
    rw [uIcc_of_le hL]
    intro u hu v hv huv
    exact hF (mem hw hw' hu) (mem hw hw' hv) (add_le_add_left huv w)
  have cmp := intervalIntegral.integral_mono_on hL (integ hab le_rfl) (integ le_rfl hab)
    (fun u hu => hF (mem le_rfl hab hu) (mem hab le_rfl hu) (add_le_add_right hab u))
  simpa only [intervalIntegral.integral_comp_add_right, zero_add, add_comm L b, add_comm L a] using cmp

/-- The last ℓ of a decreasing template minimize the integral over equal arcs
    of the full cell. This includes an arc passing through the period seam. -/
theorem tail_le_arc {F : ℝ → ℝ} {h ℓ s : ℝ} (hF : AntitoneOn F (Icc 0 h))
    (hℓ : 0 ≤ ℓ) (hℓh : ℓ ≤ h) (hs : 0 ≤ s) (hsh : s ≤ h) :
    (∫ t in h-ℓ..h, F t) ≤
      if s + ℓ ≤ h then ∫ t in s..s+ℓ, F t
      else (∫ t in s..h, F t) + ∫ t in 0..s+ℓ-h, F t := by
  split
  next hcase =>
    have cmp := shift_cmp (a := s) (b := h-ℓ) (L := ℓ) hF hℓ hs (by linarith) (by linarith)
    simpa only [sub_add_cancel] using cmp
  next hcase =>
    have cmp := shift_cmp (a := 0) (b := h-ℓ) (L := s+ℓ-h) hF (by linarith) le_rfl
      (by linarith) (by linarith)
    rw [show h-ℓ+(s+ℓ-h) = s by ring, zero_add] at cmp
    have integ {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ h) :
        IntervalIntegrable F volume u v := by
      apply AntitoneOn.intervalIntegrable
      rw [uIcc_of_le huv]
      exact hF.mono (Icc_subset_Icc hu hv)
    have split_eq := intervalIntegral.integral_add_adjacent_intervals
      (integ (u := h-ℓ) (v := s) (by linarith) (by linarith) hsh) (integ hs hsh le_rfl)
    linarith

/-- Rational part of the single-frequency rejection witness in the 180 ms example;
    this equality alone is not the physical closed-loop theorem. -/
def detNumer (x y z : ℚ) : ℚ :=
  (1 - x^2)*(1 - ((23/5)*y)^2)*z^2 +
    (94/25 - 9/25*x^2 - 4761/25*y^2 - 644/25*x*y)*z + (23/5)^2

theorem rejection_arithmetic : detNumer (4569/10000) (1895/10000) 9 =
    -(119077374287612951 / 10^16 : ℚ) := by norm_num [detNumer]

#print axioms deadlineIndex
#print axioms tail_le_arc
#print axioms rejection_arithmetic
end JFIProbe
