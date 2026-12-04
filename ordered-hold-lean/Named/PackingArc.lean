import JFI.Periodic

open Set MeasureTheory
noncomputable section
namespace JFID

variable {h : ℝ} {F : ℝ → ℝ}

/-- Restriction to a closed subinterval does not require endpoint bounds. -/
theorem packSubInt (hi : IntegrableOn F (Ioo 0 h)) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ h) : IntervalIntegrable F volume a b :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mpr
    (hi.mono_set (Ioo_subset_Ioo ha hb))

/-- A translated piece farther along the open template has smaller mass. -/
theorem packShift (hi : IntegrableOn F (Ioo 0 h)) (hm : AntitoneOn F (Ioo 0 h))
    {a b w : ℝ} (hw : 0 ≤ w) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b+w ≤ h) :
    (∫ t in b..b+w, F t) ≤ ∫ t in a..a+w, F t := by
  have int {c : ℝ} (hc : 0 ≤ c) (hch : c+w ≤ h) :
      IntervalIntegrable (fun t => F (t+c)) volume 0 w := by
    simpa only [sub_self, add_sub_cancel_left] using
      (packSubInt hi hc (le_add_of_nonneg_right hw) hch).comp_add_right c
  have cmp := intervalIntegral.integral_mono_on_of_le_Ioo hw
    (int (ha.trans hab) hb) (int ha (by linarith)) (fun t ht =>
      hm (show t+a ∈ Ioo 0 h from ⟨by linarith [ht.1], by linarith [ht.2]⟩)
        (show t+b ∈ Ioo 0 h from ⟨by linarith [ht.1], by linarith [ht.2]⟩) (by linarith))
  simpa only [intervalIntegral.integral_comp_add_right, zero_add, add_comm w b, add_comm w a]
    using cmp

def packPeriod (h : ℝ) (F : ℝ → ℝ) (x : ℝ) : ℝ := F (JFI.phase h x)

private theorem packPeriodic (hh : 0 < h) : Function.Periodic (packPeriod h F) h :=
  fun x => congrArg F (JFI.phase_periodic hh x)

/-- Interval integrability over all periods, including arcs crossing a seam. -/
theorem packPeriodInt (hh : 0 < h) (hi : IntegrableOn F (Ioo 0 h)) (a b : ℝ) :
    IntervalIntegrable (packPeriod h F) volume a b := by
  apply (packPeriodic hh).intervalIntegrable₀ hh.ne' _ a b
  apply (packSubInt hi le_rfl hh.le le_rfl).congr_uIoo
  rw [uIoo_of_le hh.le]
  intro x hx
  simp only [packPeriod, JFI.phase_of_mem_Ico hh ⟨hx.1.le, hx.2⟩]

theorem packPeriodSingle (hh : 0 < h) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ h) :
    (∫ t in a..b, packPeriod h F t) = ∫ t in a..b, F t := by
  apply intervalIntegral.integral_congr_Ioo_of_le hab
  intro t ht
  exact congrArg F (JFI.phase_of_mem_Ico hh ⟨ha.trans ht.1.le, ht.2.trans_le hb⟩)

private theorem packArcReduced (hh : 0 < h) (hi : IntegrableOn F (Ioo 0 h))
    (hm : AntitoneOn F (Ioo 0 h)) {s w : ℝ} (hs : s ∈ Icc 0 h) (hw : w ∈ Icc 0 h) :
    (∫ t in h-w..h, F t) ≤ ∫ t in s..s+w, packPeriod h F t := by
  by_cases hs' : s+w ≤ h
  · rw [packPeriodSingle hh hs.1 (by linarith [hw.1]) hs']
    simpa only [sub_add_cancel] using
      (packShift hi hm (a := s) (b := h-w) (w := w) hw.1 hs.1 (by linarith) (by linarith))
  · have hr : s+w-h ∈ Icc 0 h := ⟨by linarith, by linarith [hs.2, hw.2]⟩
    have cmp := packShift hi hm (a := 0) (b := h-w) (w := s+w-h) hr.1 le_rfl
      (by linarith [hw.2]) (by linarith [hs.2])
    rw [show h-w+(s+w-h) = s by ring, zero_add] at cmp
    have split₁ := intervalIntegral.integral_add_adjacent_intervals
      (packSubInt hi (a := h-w) (b := s) (by linarith [hw.2]) (by linarith) hs.2)
      (packSubInt hi hs.1 hs.2 le_rfl)
    have split₂ := intervalIntegral.integral_add_adjacent_intervals
      (packPeriodInt hh hi s h) (packPeriodInt hh hi h (s+w))
    have wrap := intervalIntegral.integral_comp_add_right (a := 0) (b := s+w-h) (packPeriod h F) h
    simp_rw [packPeriodic hh _, zero_add, sub_add_cancel] at wrap
    rw [← split₂, ← wrap, packPeriodSingle hh hs.1 hs.2 le_rfl,
      packPeriodSingle hh le_rfl hr.1 hr.2]
    linarith

/-- The mass on the last `w` units is at most the mass on any periodic arc of length `w`. -/
theorem packArc (hh : 0 < h) (hi : IntegrableOn F (Ioo 0 h)) (hm : AntitoneOn F (Ioo 0 h))
    (L : ℝ) {w : ℝ} (hw : w ∈ Icc 0 h) :
    (∫ t in h-w..h, F t) ≤ ∫ t in L..L+w, packPeriod h F t := by
  let s := JFI.phase h L
  let n := ⌊L/h⌋
  have eq : s+n • h = L := by simp [s, n, JFI.phase, zsmul_eq_mul]
  have shift := intervalIntegral.integral_comp_add_right (a := s) (b := s+w) (packPeriod h F) (n • h)
  simp_rw [(packPeriodic hh).zsmul n _, eq, show s+w+n • h = L+w by linarith only [eq]] at shift
  exact (packArcReduced hh hi hm (mem_Icc_of_Ico (JFI.phase_mem hh L)) hw).trans_eq shift

end JFID
