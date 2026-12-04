import JFI.Model

open Set MeasureTheory Filter
open scoped ENNReal Topology
noncomputable section
namespace JFI
namespace Lower

variable {h d γ : ℝ}

private theorem arg_mem (hh : 0 < h) (t : ℝ) : h - phase h t ∈ Icc 0 h := by
  have h₁ := (le_div_iff₀ hh).mp (Int.floor_le (t/h))
  have h₂ := (div_lt_iff₀ hh).mp (Int.lt_floor_add_one (t/h))
  unfold phase
  constructor <;> linarith

private theorem per_meas (hh : 0 < h) (P : Profile h d γ) : Measurable (per h P.φ) := by
  let g (x : ℝ) : Icc 0 h := ⟨_, arg_mem hh x⟩
  have hm : Measurable g := by
    apply Measurable.subtype_mk
    dsimp [phase]
    fun_prop
  exact (continuousOn_iff_continuous_domRestrict.mp P.cont).measurable.comp hm

private theorem per_add (hh : 0 < h) (φ : ℝ → ℝ) (n : ℕ) (x : ℝ) :
    per h φ (x + n*h) = per h φ x := by
  unfold per phase
  rw [show (x+n*h)/h = x/h+n by field_simp, Int.floor_add_natCast]
  push_cast
  congr 1
  ring

private theorem per_cell (hh : 0 < h) (φ : ℝ → ℝ) {x : ℝ} (hx : x ∈ Ico 0 h) :
    per h φ x = φ (h-x) := by
  have hf : ⌊x/h⌋ = 0 := Int.floor_eq_zero_iff.mpr
    ⟨div_nonneg hx.1 hh.le, (div_lt_one hh).mpr hx.2⟩
  simp [per, phase, hf]

/-- A finite train of `n` periods beginning at the first physical source. -/
def train (h : ℝ) (φ : ℝ → ℝ) (n : ℕ) : ℝ → ℝ :=
  (Ico h (h+n*h)).indicator (per h φ)

theorem train_memLp (hh : 0 < h) (P : Profile h d γ) (n : ℕ) :
    MemLp (train h P.φ n) 2 volume := by
  unfold train
  rw [memLp_indicator_iff_restrict measurableSet_Ico]
  apply MemLp.of_bound (per_meas hh P).aestronglyMeasurable (P.φ h)
  apply Eventually.of_forall
  intro t
  rw [Real.norm_eq_abs, per, abs_of_nonneg (P.nonneg _ (arg_mem hh t))]
  exact P.mono (arg_mem hh t) ⟨hh.le, le_rfl⟩ (arg_mem hh t).2

private theorem active_window {S : Schedule h d} {k : ℕ} {t : ℝ}
    (ht : t ∈ Ico (S.a k) (S.a (k+1))) : S.window t = Ioc (S.s k) t := by
  ext v
  constructor
  · rintro ⟨j, hj, hj', hv, hv'⟩
    have he : j = k := by
      rcases lt_trichotomy j k with h'|he|h'
      · exact False.elim ((not_lt_of_ge ((S.ordered (Nat.succ_le_of_lt h')).trans ht.1)) hj')
      · exact he
      · exact False.elim ((not_lt_of_ge ((S.ordered (Nat.succ_le_of_lt h')).trans hj)) ht.2)
    subst j
    exact ⟨hv, hv'⟩
  · intro hv
    exact ⟨k, ht.1, ht.2, hv.1, hv.2⟩

/-- Interior output cells of a finite train reproduce the profile exactly. -/
theorem train_output (hh : 0 < h) (hd : 0 ≤ d) (P : Profile h d γ) (n k : ℕ)
    {x : ℝ} (hx : x ∈ Ico 0 h) (hend : x+(h+d+k*h) < h+n*h) :
    (uniform h d hh hd).output (train h P.φ n) (x+(h+d+k*h)) = γ * P.φ x := by
  let s := (k:ℝ)*h+h
  let t := x+(h+d+k*h)
  have ht : t ∈ Ico ((uniform h d hh hd).a k) ((uniform h d hh hd).a (k+1)) := by
    change _ ≤ _ ∧ _ < _
    dsimp [t, uniform]
    push_cast
    constructor <;> linarith [hx.1, hx.2]
  have hs : h ≤ s := by dsimp [s]; nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hh.le]
  have htt : t = d+x+s := by dsimp [t,s]; ring
  have hL : 0 ≤ d+x := add_nonneg hd hx.1
  change (∫ v in (uniform h d hh hd).window t, _) = _
  rw [active_window ht]
  change (∫ v in Ioc s t, train h P.φ n v) = _
  calc
    _ = ∫ v in Ioc s t, per h P.φ v := setIntegral_congr_fun measurableSet_Ioc fun v hv =>
      indicator_of_mem (show v ∈ Ico h (h+n*h) from ⟨hs.trans hv.1.le, hv.2.trans_lt hend⟩) _
    _ = ∫ v in (0:ℝ)..d+x, per h P.φ (v+s) := by
      rw [intervalIntegral.integral_comp_add_right, zero_add, ← htt,
        intervalIntegral.integral_of_le (by linarith : s ≤ t)]
    _ = prim h P.φ (d+x) := by
      have he (v : ℝ) : per h P.φ (v+s) = per h P.φ v := by
        rw [show s = ((k+1 : ℕ):ℝ)*h by dsimp [s]; push_cast; ring, per_add hh]
      simp only [he, prim]
    _ = _ := P.eqn _ ⟨hx.1, hx.2.le⟩

/-- Add the cell masses using disjoint half-open intervals. -/
private theorem block {F : ℝ → ℝ≥0∞} {b h : ℝ} (hh : 0 ≤ h) (n : ℕ) (A : ℝ≥0∞)
    (hc : ∀ k : ℕ, k < n → ∫⁻ x in Ico 0 h, F (x+(b+k*h)) = A) :
    ∫⁻ t in Ico b (b+n*h), F t = n*A := by
  induction n with
  | zero => simp
  | succ n ih =>
    let u := b+n*h
    have hu : b ≤ u := le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hh)
    have he : b+(n+1:ℕ)*h = h+u := by dsimp [u]; push_cast; ring
    have hm := (measurePreserving_add_right volume u).setLIntegral_comp_emb
      (MeasurableEquiv.addRight u).measurableEmbedding F (Ico 0 h)
    rw [image_add_const_Ico, zero_add] at hm
    rw [he, ← Ico_union_Ico_eq_Ico hu (le_add_of_nonneg_left hh),
      lintegral_union measurableSet_Ico Ico_disjoint_Ico_same, ← hm]
    rw [hc n (Nat.lt_succ_self n), ih (fun k hk => hc k (Nat.lt_succ_of_lt hk))]
    simp [add_mul]

private def mass (h : ℝ) (φ : ℝ → ℝ) := ∫⁻ x in Ico 0 h, ‖φ x‖ₑ ^ 2

private theorem train_energy (hh : 0 < h) (φ : ℝ → ℝ) (n : ℕ) :
    energy (train h φ n) = n * mass h φ := by
  let s := Ico h (h+n*h)
  have hind (t : ℝ) : ‖train h φ n t‖ₑ ^ 2 = s.indicator (fun x => ‖per h φ x‖ₑ ^ 2) t := by
    by_cases ht : t ∈ s <;> simp [train, ← show s = Ico h (h+n*h) from rfl, ht]
  simp only [energy, hind, lintegral_indicator (show MeasurableSet s from measurableSet_Ico)]
  apply block hh.le
  intro k _
  calc
    _ = ∫⁻ x in Ico 0 h, ‖φ (h-x)‖ₑ ^ 2 := by
      apply setLIntegral_congr_fun measurableSet_Ico
      intro x hx
      dsimp only
      rw [show h+k*h = ((k+1 : ℕ):ℝ)*h by push_cast; ring, per_add hh, per_cell hh φ hx]
    _ = ∫⁻ x in Ioc 0 h, ‖φ x‖ₑ ^ 2 := by
      simpa only [image_const_sub_Ico, sub_self, sub_zero] using
        (volume.measurePreserving_sub_left h).setLIntegral_comp_emb
          (MeasurableEquiv.subLeft h).measurableEmbedding (fun x => ‖φ x‖ₑ ^ 2) (Ico 0 h)
    _ = _ := by unfold mass; rw [Measure.restrict_congr_set (μ := volume) Ico_ae_eq_Ioc]

private theorem mass_ne_top (hh : 0 < h) (P : Profile h d γ) : mass h P.φ ≠ ⊤ := by
  have hB : mass h P.φ ≤ ∫⁻ _ in Ico 0 h, ‖P.φ h‖ₑ ^ 2 := by
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ico] with x hx
    have hx' : x ∈ Icc 0 h := ⟨hx.1, hx.2.le⟩
    rw [Real.enorm_of_nonneg (P.nonneg _ hx'), Real.enorm_of_nonneg (P.nonneg _ ⟨hh.le, le_rfl⟩)]
    exact pow_le_pow_left' (ENNReal.ofReal_le_ofReal (P.mono hx' ⟨hh.le, le_rfl⟩ hx.2.le)) _
  apply ne_top_of_le_ne_top _ hB
  simp [Real.volume_Ico, ENNReal.mul_ne_top]

private theorem mass_pos (hh : 0 < h) (P : Profile h d γ) : 0 < mass h P.φ := by
  let a := h/2
  have ha : 0 < a := half_pos hh
  have hah : a < h := half_lt_self hh
  have hm : (∫⁻ _ in Ico a h, ‖P.φ a‖ₑ ^ 2) ≤ ∫⁻ x in Ico a h, ‖P.φ x‖ₑ ^ 2 := by
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ico] with x hx
    have hx' : x ∈ Icc 0 h := ⟨ha.le.trans hx.1, hx.2.le⟩
    have ha' : a ∈ Icc 0 h := ⟨ha.le, hah.le⟩
    rw [Real.enorm_of_nonneg (P.nonneg _ ha'), Real.enorm_of_nonneg (P.nonneg _ hx')]
    exact pow_le_pow_left' (ENNReal.ofReal_le_ofReal (P.mono ha' hx' hx.1)) _
  refine lt_of_lt_of_le ?_ (hm.trans (lintegral_mono_set (Ico_subset_Ico ha.le le_rfl)))
  simp only [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ico]
  rw [Real.enorm_of_nonneg (P.nonneg _ ⟨ha.le, hah.le⟩)]
  exact pos_iff_ne_zero.mpr (mul_ne_zero
    (pow_ne_zero _ (ENNReal.ofReal_pos.mpr (P.pos a ⟨ha, hah.le⟩)).ne')
    (ENNReal.ofReal_pos.mpr (sub_pos.mpr hah)).ne')

private theorem output_bound (hh : 0 < h) (hd : 0 ≤ d) (hg : 0 < γ) (P : Profile h d γ)
    (n m : ℕ) (hm : d ≤ m*h) :
    n * (ENNReal.ofReal γ ^ 2 * mass h P.φ) ≤ energy
      ((uniform h d hh hd).output (train h P.φ (n+m))) := by
  let S := uniform h d hh hd
  let f := train h P.φ (n+m)
  let A := ENNReal.ofReal γ ^ 2 * mass h P.φ
  let F := fun t => ‖S.output f t‖ₑ ^ 2
  have hc (k : ℕ) (hk : k < n) : (∫⁻ x in Ico 0 h, F (x+(h+d+k*h))) = A := by
    calc
      _ = ∫⁻ x in Ico 0 h, ENNReal.ofReal γ ^ 2 * ‖P.φ x‖ₑ ^ 2 := by
        apply setLIntegral_congr_fun measurableSet_Ico
        intro x hx
        have hk' : (k:ℝ)+1 ≤ n := by exact_mod_cast Nat.succ_le_of_lt hk
        have he : x+(h+d+k*h) < h+(n+m:ℕ)*h := by
          push_cast
          nlinarith [mul_le_mul_of_nonneg_right hk' hh.le, hx.2]
        change ‖S.output f _‖ₑ ^ 2 = _
        rw [train_output hh hd P _ _ hx he, enorm_mul, mul_pow, Real.enorm_of_nonneg hg.le]
      _ = _ := lintegral_const_mul' _ _ (by simp)
  exact (block hh.le n A hc).symm.le.trans (setLIntegral_le_lintegral _ F)

end Lower

/-- Every gain bound on the uniform half-line schedule dominates the profile eigenvalue.
Only finite, compactly supported input trains are tested. -/
theorem uniform_lower {h d γ C : ℝ} (hh : 0 < h) (hd : 0 ≤ d) (hg : 0 < γ)
    (P : Profile h d γ) (hC : IsGain (uniform h d hh hd) C) : γ ≤ C := by
  obtain ⟨m, hm⟩ := exists_nat_gt (d/h)
  have hm' := ((div_lt_iff₀ hh).mp hm).le
  have hA := Lower.mass_ne_top hh P
  have hAp := ENNReal.toReal_pos (Lower.mass_pos hh P).ne' hA
  have hbound (n : ℕ) : (n:ℝ) * γ^2 ≤ C^2 * (n+m) := by
    have he := (Lower.output_bound hh hd hg P n m hm').trans
      (hC.2 _ (Lower.train_memLp hh P (n+m)))
    rw [Lower.train_energy hh] at he
    have hr := ENNReal.toReal_mono (by finiteness) he
    simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_natCast,
      ENNReal.toReal_ofReal hg.le, ENNReal.toReal_ofReal hC.1, Nat.cast_add] at hr
    rw [ENNReal.toReal_add (by simp) (by simp)] at hr
    apply le_of_mul_le_mul_right (a := (Lower.mass h P.φ).toReal) _ hAp
    simpa only [ENNReal.toReal_natCast, mul_assoc] using hr
  by_contra! hlt
  have hgap : 0 < γ^2-C^2 := by nlinarith [hC.1, mul_pos (sub_pos.mpr hlt) (show 0 < γ+C by linarith [hC.1])]
  obtain ⟨n, hn⟩ := exists_nat_gt (C^2*m/(γ^2-C^2))
  nlinarith [(div_lt_iff₀ hgap).mp hn, hbound n]

end JFI
