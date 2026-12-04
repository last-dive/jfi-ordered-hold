import Named.CellModel

open Set MeasureTheory JFIWeighted
noncomputable section
namespace JFID

private def slice (h α L : ℝ) (f : ℝ → ℝ) (w : ℝ) := kernel h 0 α L w * f w

/-- Read the first (possibly partial) reflected period in the cell coordinate. -/
private theorem short_reflection {h α b : ℝ} {f : ℝ → ℝ} (hh : 0 < h) (hb : b ∈ Icc 0 h) :
    wprim h α f b = ∫ w in h-b..h, Real.exp (α*(b+w-h)) * f w := by
  let F := fun w => Real.exp (α*(b+w-h)) * f w
  calc
    _ = ∫ t in 0..b, F (h-t) := by
      apply intervalIntegral.integral_congr_Ioo_of_le hb.1
      intro t ht
      simp only [F, JFI.per, JFI.phase_of_mem_Ico hh ⟨ht.1.le, ht.2.trans_le hb.2⟩,
        show b+(h-t)-h = b-t by ring]
    _ = _ := by simpa only [sub_zero] using
        (intervalIntegral.integral_comp_sub_left (a := 0) (b := b) F h)

private def SliceLaw (h α : ℝ) (f : ℝ → ℝ) (L : ℝ) :=
  IntervalIntegrable (slice h α L f) volume 0 h ∧
    (∫ w in 0..h, slice h α L f w) = wprim h α f L

/-- On the first period the floor is zero or one, split at `h-b`. -/
private theorem slice_base {h α b : ℝ} {f : ℝ → ℝ} (hh : 0 < h)
    (hf : ContinuousOn f (Icc 0 h)) (hb : b ∈ Icc 0 h) : SliceLaw h α f b := by
  have ha : 0 ≤ h-b := sub_nonneg.mpr hb.2
  have hab : h-b ≤ h := sub_le_self _ hb.1
  let F := fun w => Real.exp (α*(b+w-h)) * f w
  have before : EqOn (slice h α b f) (fun _ => 0) (Ioo 0 (h-b)) := by
    intro w hw
    have hz : ⌊(b+w)/h⌋₊ = 0 := Nat.floor_eq_zero.mpr ((div_lt_one hh).mpr (by linarith [hw.2]))
    simp [slice, kernel, hz]
  have after : EqOn (slice h α b f) F (Ioo (h-b) h) := by
    intro w hw
    have hz : ⌊(b+w)/h⌋₊ = 1 := (Nat.floor_eq_iff' one_ne_zero).mpr (by
      push_cast
      constructor
      · exact (one_le_div hh).mpr (by linarith [hw.1])
      · exact (div_lt_iff₀ hh).mpr (by linarith [hw.2, hb.2]))
    simp [slice, kernel, hz, F]
  have hi₀ : IntervalIntegrable (slice h α b f) volume 0 (h-b) :=
    (intervalIntegrable_congr_uIoo (by simpa only [uIoo_of_le ha] using before)).mpr intervalIntegrable_const
  have hi₁ : IntervalIntegrable (slice h α b f) volume (h-b) h := by
    apply (intervalIntegrable_congr_uIoo (by simpa only [uIoo_of_le hab] using after)).mpr
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab]
    exact (by fun_prop : Continuous (fun w : ℝ => Real.exp (α*(b+w-h)))).continuousOn.mul
      (hf.mono (Icc_subset_Icc_left ha))
  refine ⟨hi₀.trans hi₁, ?_⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals hi₀ hi₁,
    intervalIntegral.integral_congr_Ioo_of_le ha before,
    intervalIntegral.integral_congr_Ioo_of_le hab after, short_reflection hh hb]
  simp [F]

/-- Adding one period increments the actual floor and exposes its first summand. -/
private theorem slice_step_point {h α L w : ℝ} (f : ℝ → ℝ) (hh : 0 < h)
    (hL : 0 ≤ L) (hw : 0 ≤ w) : slice h α (L+h) f w =
      slice h α L f w + Real.exp (α*(L+w)) * f w := by
  unfold slice kernel
  simp only [add_zero]
  have he : (L+h+w)/h = (L+w)/h + 1 := by field_simp; ring
  rw [he, Nat.floor_add_one (div_nonneg (add_nonneg hL hw) hh.le), Finset.sum_range_succ']
  simp only [Nat.cast_add_one, Nat.cast_zero, zero_add, one_mul,
    show L+h+w-h = L+w by ring,
    show ∀ k : ℕ, L+h+w-((k:ℝ)+1+1)*h = L+w-((k:ℝ)+1)*h by intro k; ring]
  exact add_mul _ _ _

private theorem slice_step {h α L : ℝ} {f : ℝ → ℝ} (hh : 0 < h)
    (hf : ContinuousOn f (Icc 0 h)) (hL : 0 ≤ L) (ih : SliceLaw h α f L) :
    SliceLaw h α f (L+h) := by
  let G := fun w => Real.exp (α*(L+w)) * f w
  have hg : IntervalIntegrable G volume 0 h := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hh.le]
    exact (by fun_prop : Continuous (fun w : ℝ => Real.exp (α*(L+w)))).continuousOn.mul hf
  have eqn : EqOn (slice h α (L+h) f) (fun w => slice h α L f w + G w) (Ioo 0 h) :=
    fun w hw => slice_step_point f hh hL hw.1.le
  refine ⟨(intervalIntegrable_congr_uIoo (by simpa only [uIoo_of_le hh.le] using eqn)).mpr
    (ih.1.add hg), ?_⟩
  rw [intervalIntegral.integral_congr_Ioo_of_le hh.le eqn, intervalIntegral.integral_add ih.1 hg,
    ih.2, JFIC.wprim_period_step hh hf, short_reflection hh (show h ∈ Icc 0 h from ⟨hh.le, le_rfl⟩),
    sub_self, ← intervalIntegral.integral_const_mul]
  congr 1
  apply intervalIntegral.integral_congr
  intro w _
  dsimp [G]
  rw [← mul_assoc, ← Real.exp_add]
  congr 2
  ring

/-- Integrating an explicit floor-sum row on the open cell recovers the weighted
reflected primitive, including the cases of zero length and exact whole periods. -/
theorem kernel_cell {h d α : ℝ} (hh : 0 < h) (hd : 0 ≤ d) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 h)) {u : ℝ} (hu : u ∈ Icc 0 h) :
    (∫ w, kernel h d α u w * f w ∂μ h) = JFIWeighted.cell h d α f u := by
  let L := d+u
  have hL : 0 ≤ L := add_nonneg hd hu.1
  let b := JFIC.remLen h L
  have hb := JFIC.cell_remLen_mem hh hL
  have iter (n : ℕ) : SliceLaw h α f (b + (n:ℝ)*h) := by
    induction n with
    | zero => simpa only [Nat.cast_zero, zero_mul, add_zero] using
                (slice_base (α := α) hh hf ⟨hb.1, hb.2.le⟩)
    | succ n ih =>
      rw [Nat.cast_succ, show b+((n:ℝ)+1)*h = (b+(n:ℝ)*h)+h by ring]
      exact slice_step hh hf (add_nonneg hb.1 (mul_nonneg (Nat.cast_nonneg _) hh.le)) ih
  have full := iter (JFI.turns h L)
  rw [show b+(JFI.turns h L : ℝ)*h = L by dsimp [b, JFIC.remLen]; ring] at full
  rw [μ, Measure.restrict_congr_set (Ioo_ae_eq_Ioc (a := 0) (b := h)),
    ← intervalIntegral.integral_of_le hh.le]
  calc
    _ = ∫ w in 0..h, slice h α L f w := by
      apply intervalIntegral.integral_congr
      intro w _
      simp only [slice, kernel, L, add_zero, show u+w+d = d+u+w by ring]
    _ = _ := full.2

end JFID
