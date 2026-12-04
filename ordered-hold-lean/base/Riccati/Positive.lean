import Riccati.Model

open Set MeasureTheory Filter JFIWeighted
noncomputable section
namespace JFIC

/-- A nonzero right endpoint gives positive mass at the *start* of every
reflected window of positive length, including arbitrarily short windows. -/
theorem wprim_pos {h α L : ℝ} {f : ℝ → ℝ} (hh : 0<h) (hL : 0<L)
    (hf : Good h f) (hend : 0 < f h) : 0 < wprim h α f L := by
  let s := min h L
  have hs : 0 < s := lt_min hh hL
  have mem (v : ℝ) (hv : v ∈ Icc 0 s) : h-v ∈ Icc 0 h :=
    ⟨sub_nonneg.mpr (hv.2.trans (min_le_left ..)), sub_le_self _ hv.1⟩
  let k := fun v : ℝ => Real.exp (α*(L-v))
  have hk : Continuous k := by dsimp [k]; fun_prop
  have hsmall : 0 < ∫ v in 0..s, k v * f (h-v) := by
    apply intervalIntegral.integral_pos hs
      (hk.continuousOn.mul (hf.cont.comp (continuous_const.sub continuous_id).continuousOn (fun v hv => mem v hv)))
    · exact fun v hv => mul_nonneg (Real.exp_pos _).le (hf.nn _ (mem v ⟨hv.1.le,hv.2⟩))
    · exact ⟨0, ⟨le_rfl, hs.le⟩, by simpa [k] using mul_pos (Real.exp_pos (α*(L-0))) hend⟩
  have he : (∫ v in 0..s, k v * JFI.per h f v) = ∫ v in 0..s, k v * f (h-v) := by
    apply intervalIntegral.integral_congr_Ioo_of_le hs.le
    intro v hv
    change k v * JFI.per h f v = k v * f (h-v)
    rw [JFI.per, JFI.phase_of_mem_Ico hh ⟨hv.1.le, hv.2.trans_le (min_le_left ..)⟩]
  rw [← he] at hsmall
  exact hsmall.trans_le (intervalIntegral.integral_mono_interval le_rfl hs.le (min_le_right ..)
    (Eventually.of_forall fun v => mul_nonneg (Real.exp_pos _).le (per_nonneg hh hf v))
    (wprim_intervalIntegrable hh hf.cont L 0 L))

/-- Positivity is proved for the physical half-line norm using a finite-train
cell test; it is not imposed as a hypothesis in the evaluation theorem. -/
theorem gain_pos {h d α : ℝ} (hh : 0<h) (hd : 0≤d) (ha : 0≤α) : 0 < gain hh hd ha := by
  let one : ℝ → ℝ := fun _ => 1
  have good : Good h one := ⟨continuousOn_const, fun _ _ _ _ _ => le_rfl, fun _ _ => zero_le_one⟩
  have kc := cell_good hh hd ha good
  have atH : 0 < cell h d α one h := wprim_pos hh (add_pos_of_nonneg_of_pos hd hh) good zero_lt_one
  have hn : 0 < cellNorm h (cell h d α one) := by
    apply Real.sqrt_pos.mpr
    exact intervalIntegral.integral_pos hh (kc.cont.pow 2) (fun x _ => sq_nonneg _)
      ⟨h, ⟨hh.le, le_rfl⟩, sq_pos_of_pos atH⟩
  have test := uniform_cell_bound hh hd ha (half_gain_norm hh hd ha (JFI.uniform h d hh hd)) one good
  by_contra! bad
  have he := le_antisymm bad (norm_nonneg _)
  change cellNorm h (cell h d α one) ≤ gain hh hd ha * cellNorm h one at test
  rw [he, zero_mul] at test
  exact hn.not_ge test

end JFIC
