import Named.ClosedModel

open Set MeasureTheory Filter
open scoped ENNReal
noncomputable section
namespace JFID.CL

variable {h d α γ T : ℝ}

/-- Input to the conjugated link, extended by zero on both sides of the horizon. -/
def portCut (α T : ℝ) (y : ℝ → ℝ) :=
  (Icc 0 T).indicator (fun v => Real.exp (α*v) * y v)

theorem port_weight_mem (ha : 0 ≤ α) {y : ℝ → ℝ}
    (hy : MemLp y 2 (volume.restrict (Icc 0 T))) :
    MemLp (fun t => Real.exp (α*t) * y t) 2 (volume.restrict (Icc 0 T)) := by
  have hw : Continuous (fun t : ℝ => Real.exp (α*t)) := by fun_prop
  refine hy.of_le_mul (c := Real.exp (α*T)) (hw.aestronglyMeasurable.mul hy.1) ?_
  filter_upwards [ae_restrict_mem (μ := volume) (s := Icc 0 T) measurableSet_Icc] with t ht
  rw [norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 ha)) (norm_nonneg _)

theorem portCut_mem (ha : 0 ≤ α) {y : ℝ → ℝ}
    (hy : MemLp y 2 (volume.restrict (Icc 0 T))) : MemLp (portCut α T y) 2 volume :=
  (memLp_indicator_iff_restrict measurableSet_Icc).mpr (port_weight_mem ha hy)

/-- On the horizon the conjugated kernel cancels the weight inside every physical window. -/
theorem portCut_raw (S : JFI.Schedule h d) (y : ℝ → ℝ) {t : ℝ} (ht : t ≤ T) :
    JFIWeighted.raw α S (portCut α T y) t = Real.exp (α*t) * S.output y t := by
  rw [JFIWeighted.raw, JFI.Schedule.output, ← integral_const_mul]
  apply setIntegral_congr_fun (S.window_meas t)
  intro v hv
  have hv' := S.window_nonnegative t hv
  have hmem : v ∈ Icc 0 T := ⟨hv'.1, hv'.2.trans ht⟩
  dsimp only
  rw [portCut, indicator_of_mem hmem, ← mul_assoc, ← Real.exp_add]
  congr 2
  ring

private theorem port_real_energy {u : ℝ → ℝ} (hu : MemLp u 2 volume) :
    (JFI.energy u).toReal = ∫ t, u t ^ 2 := by
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun t => sq_nonneg (u t)) hu.integrable_sq.1]
  unfold JFI.energy
  congr 1
  apply lintegral_congr
  intro t
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _) 2, Real.norm_eq_abs, sq_abs]

private theorem port_raw_mem (S : JFI.Schedule h d) {c : ℝ} (hc : JFIWeighted.WGain α S c)
    {f : ℝ → ℝ} (hf : MemLp f 2 volume) : MemLp (JFIWeighted.raw α S f) 2 volume :=
  ⟨JFIWeighted.raw_aesm α S hf.1, ((JFI.energy_bound_iff _ _ _).mp (hc.2 _ hf)).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.2)⟩

theorem port_output_mem (hh : 0<h) (hd : 0≤d) (ha : 0≤α) (S : JFI.Schedule h d)
    (y : ℝ → ℝ) (hy : MemLp y 2 (volume.restrict (Icc 0 T))) :
    MemLp (fun t => Real.exp (α*t) * S.output y t) 2 (volume.restrict (Icc 0 T)) := by
  apply ((port_raw_mem S (JFIWeighted.half_gain_norm hh hd ha S) (portCut_mem ha hy)).restrict _).ae_eq
  filter_upwards [ae_restrict_mem (μ := volume) (s := Icc 0 T) measurableSet_Icc] with t ht
  exact portCut_raw S y ht.2

/-- The exact signed half-line norm controls the hard (finite horizon) estimate.
Only inputs are truncated; the output tail is dropped by nonnegativity. -/
theorem hard_port (hh : 0<h) (hd : 0≤d) (ha : 0≤α) (hT : 0≤T) (S : JFI.Schedule h d)
    (hγ : JFIC.gain hh hd ha ≤ γ) (y : ℝ → ℝ) (hy : MemLp y 2 (volume.restrict (Icc 0 T))) :
    (∫ t in 0..T, (Real.exp (α*t) * S.output y t)^2) ≤
      γ^2 * ∫ t in 0..T, (Real.exp (α*t) * y t)^2 := by
  let u := portCut α T y
  have hu : MemLp u 2 volume := portCut_mem ha hy
  have hc := JFIWeighted.half_gain_norm hh hd ha S
  have hle := (JFIWeighted.le_uniform hh hd ha S).trans hγ
  have ho := port_raw_mem S hc hu
  have hu' : JFI.energy u ≠ ∞ := by
    rw [JFI.energy_eq_eLpNorm_sq]; exact ENNReal.pow_ne_top hu.2.ne
  have hm := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) hu') (hc.2 u hu)
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hc.1,
    port_real_energy hu, port_real_energy ho] at hm
  have heqin : (∫ v, u v ^ 2) = ∫ v in Icc 0 T, (Real.exp (α*v) * y v)^2 := by
    rw [← integral_indicator measurableSet_Icc]
    apply integral_congr_ae; apply ae_of_all; intro v
    by_cases hv : v ∈ Icc 0 T <;> simp [u, portCut, hv]
  rw [intervalIntegral.integral_of_le hT, intervalIntegral.integral_of_le hT,
    ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc, ← heqin]
  calc
    _ = ∫ t in Icc 0 T, JFIWeighted.raw α S u t ^ 2 := by
      apply setIntegral_congr_fun measurableSet_Icc
      intro t ht
      exact congrArg (· ^ 2) (portCut_raw (α := α) S y ht.2).symm
    _ ≤ ∫ t, JFIWeighted.raw α S u t ^ 2 :=
      setIntegral_le_integral ho.integrable_sq (ae_of_all _ fun t => sq_nonneg _)
    _ ≤ _ := hm.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hc.1 hle 2)
      (integral_nonneg fun _ => sq_nonneg _))

/-- The delivered sample precedes t. Subtract the two displacement equations;
there is no assumption relating the independent initial held value to x 0. -/
theorem window_displacement (S : JFI.Schedule h d) (x y : ℝ → ℝ)
    (hy : MemLp y 2 (volume.restrict (Icc 0 T)))
    (hx : ∀ t ∈ Icc 0 T, x t = x 0 + ∫ v in 0..t, y v)
    {k : ℕ} {t : ℝ} (ht : t ∈ Icc 0 T) (hk : t ∈ Ico (S.a k) (S.a (k+1))) :
    x (S.s k) - x t = -S.output y t := by
  have hs : 0 ≤ S.s k := S.s0.trans (S.inc.monotone (Nat.zero_le k))
  have hst := (S.after k).trans hk.1
  have hi : IntegrableOn y (Icc 0 T) := hy.integrable (by norm_num)
  have hi' (v) (hv : v ∈ Icc 0 T) : IntervalIntegrable y volume 0 v :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hv.1).mpr (hi.mono_set (Icc_subset_Icc_right hv.2))
  have hs' : S.s k ∈ Icc 0 T := ⟨hs, hst.trans ht.2⟩
  have ia := hi' _ hs'
  have ib := ia.symm.trans (hi' _ ht)
  rw [JFI.Schedule.output, S.window_holding k hk, ← intervalIntegral.integral_of_le hst,
    hx _ hs', hx _ ht, ← intervalIntegral.integral_add_adjacent_intervals ia ib]
  ring

/-- Physical half-line input class of the finite cutoff. -/
def portHalf (ha : 0 ≤ α) (y : ℝ → ℝ) (hy : MemLp y 2 (volume.restrict (Icc 0 T))) : JFI.HalfL2 :=
  ((portCut_mem ha hy).restrict (Ici 0)).toLp (portCut α T y)

/-- On the finite horizon the *signed* half-link acts by minus the weighted physical window. -/
theorem portHalf_signed (hh : 0<h) (hd : 0≤d) (ha : 0≤α) (S : JFI.Schedule h d)
    (y : ℝ → ℝ) (hy : MemLp y 2 (volume.restrict (Icc 0 T))) :
    ⇑(JFIWeighted.weightedHalfLink hh hd ha S (portHalf ha y hy)) =ᵐ[volume.restrict (Icc 0 T)]
      (fun t => -(Real.exp (α*t) * S.output y t)) := by
  have he : ⇑(portHalf ha y hy) =ᵐ[volume.restrict (Ici 0)] portCut α T y := MemLp.coeFn_toLp _
  have hw := JFIWeighted.half_ae hh hd ha S (portHalf ha y hy)
  rw [JFIWeighted.raw_congr_half α S he] at hw
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (Icc_subset_Ici_self : Icc (0 : ℝ) T ⊆ Ici 0) hw,
    ae_restrict_mem (μ := volume) (s := Icc 0 T) measurableSet_Icc] with t hwt ht
  exact hwt.trans (congrArg Neg.neg (portCut_raw S y ht.2))

/-- Scalar version of `hold`, with an independent initial held coordinate. -/
def scalarHold (S : JFI.Schedule h d) (u : ℝ) (x : ℝ → ℝ) (t : ℝ) :=
  if ht : S.a 0 ≤ t then x (S.s (S.holding_exists ht).exists.choose) else u

/-- The weighted held error with the independent startup contribution excluded. -/
def port (α : ℝ) (S : JFI.Schedule h d) (u : ℝ) (x : ℝ → ℝ) (t : ℝ) :=
  if t < S.a 0 then 0 else Real.exp (α*t) * (scalarHold S u x t - x t)

theorem port_eq_neg_output (S : JFI.Schedule h d) (x y : ℝ → ℝ) (u : ℝ)
    (hy : MemLp y 2 (volume.restrict (Icc 0 T)))
    (hx : ∀ t ∈ Icc 0 T, x t = x 0 + ∫ v in 0..t, y v) {t : ℝ} (ht : t ∈ Icc 0 T) :
    port α S u x t = -(Real.exp (α*t) * S.output y t) := by
  by_cases hb : t < S.a 0
  · simp [port, hb, JFI.Schedule.output, S.window_before hb]
  · have ha := le_of_not_gt hb
    rw [port, if_neg hb, scalarHold, dif_pos ha,
      window_displacement S x y hy hx ht (S.holding_exists ha).exists.choose_spec, mul_neg]

/-- Trajectory formulation of `hard_port`: use the actually applied sample,
not the latest sampled value, and do not charge the startup to derivative energy. -/
theorem scalar_port (hh : 0<h) (hd : 0≤d) (ha : 0≤α) (hT : 0≤T) (S : JFI.Schedule h d)
    (hγ : JFIC.gain hh hd ha ≤ γ) (x y : ℝ → ℝ) (u : ℝ)
    (hy : MemLp y 2 (volume.restrict (Icc 0 T)))
    (hx : ∀ t ∈ Icc 0 T, x t = x 0 + ∫ v in 0..t, y v) :
    (∫ t in 0..T, (port α S u x t)^2) ≤ γ^2 * ∫ t in 0..T, (Real.exp (α*t) * y t)^2 := by
  refine le_trans (le_of_eq ?_) (hard_port hh hd ha hT S hγ y hy)
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hT]
  intro t ht
  simp only [port_eq_neg_output S x y u hy hx ht, neg_sq]

/-- Exact signed decomposition of the model's actual held-coordinate port. -/
theorem Vw_sub_startVec {m : ℕ} {n : Fin m → ℕ} {B : Budget m} (S : Sched B)
    (u : Vec n) (x : ℝ → Vec n) (j : Idx n) (y : ℝ → ℝ)
    (hy : MemLp y 2 (volume.restrict (Icc 0 T)))
    (hx : ∀ t ∈ Icc 0 T, x t j = x 0 j + ∫ v in 0..t, y v) {t : ℝ} (ht : t ∈ Icc 0 T) :
    Vw α S u x t j - startVec α S u x t j = -(Real.exp (α*t) * (S j.1).output y t) := by
  rw [← port_eq_neg_output (S j.1) (fun v => x v j) y (u j) hy hx ht]
  by_cases hb : t < (S j.1).a 0
  · simp [Vw, hold, startVec, port, hb, not_le.mpr hb]
  · simp [Vw, hold, startVec, port, scalarHold, hb]

end JFID.CL
