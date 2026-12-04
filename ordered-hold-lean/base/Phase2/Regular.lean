import Phase2.Model

open Set MeasureTheory Filter
open scoped ENNReal
noncomputable section
namespace JFI180

section Channel
variable {h d' : ℝ} (S : JFI.Schedule h d') (u : ℝ) (f : ℝ → ℝ)

theorem held_before {t : ℝ} (ht : t < S.a 0) : held S u f t = u := by
  simp [held, not_le.mpr ht]

theorem held_active {k : ℕ} {t : ℝ} (ht : t ∈ Ico (S.a k) (S.a (k+1))) :
    held S u f t = f (S.s k) := by
  have h0 := (S.ordered (Nat.zero_le k)).trans ht.1
  rw [held, dif_pos h0, (S.holding_exists h0).unique (S.holding_exists h0).exists.choose_spec ht]

/-- No measurability of the source path is needed: the held path is constant
    on each of a countable family of half-open intervals (including tied updates). -/
theorem held_measurable : Measurable (held S u f) := by
  intro b _
  have e : held S u f ⁻¹' b = (Iio (S.a 0) ∩ { _t : ℝ | u ∈ b }) ∪
      ⋃ k : ℕ, Ico (S.a k) (S.a (k+1)) ∩ { _t : ℝ | f (S.s k) ∈ b } := by
    ext t
    change held S u f t ∈ b ↔ (t < S.a 0 ∧ u ∈ b) ∨ t ∈ ⋃ k : ℕ, _
    simp only [mem_iUnion, mem_inter_iff, mem_ofPred_eq]
    constructor
    · intro hb
      by_cases h0 : S.a 0 ≤ t
      · obtain ⟨k, hk⟩ := (S.holding_exists h0).exists
        exact Or.inr ⟨k, hk, held_active S u f hk ▸ hb⟩
      · exact Or.inl ⟨lt_of_not_ge h0, held_before S u f (lt_of_not_ge h0) ▸ hb⟩
    · rintro (⟨h0, hu⟩ | ⟨k, hk, hb⟩)
      · rwa [held_before S u f h0]
      · rwa [held_active S u f hk]
  rw [e]
  exact (measurableSet_Iio.inter (.const _)).union
    (MeasurableSet.iUnion fun _ => measurableSet_Ico.inter (.const _))

theorem sample_mem_history {k : ℕ} {t : ℝ} (ht : S.a k ≤ t) : S.s k ∈ Icc 0 t :=
  ⟨S.s0.trans (S.inc.monotone (Nat.zero_le _)), (S.after k).trans ht⟩

theorem held_causal {f g : ℝ → ℝ} {t : ℝ} (he : EqOn f g (Icc 0 t)) :
    held S u f t = held S u g t := by
  by_cases h0 : S.a 0 ≤ t
  · obtain ⟨k, hk⟩ := (S.holding_exists h0).exists
    rw [held_active S u f hk, held_active S u g hk]
    exact he (sample_mem_history S hk.1)
  · rw [held_before S u f (lt_of_not_ge h0), held_before S u g (lt_of_not_ge h0)]

theorem held_norm_le {T t C : ℝ} (ht : t ≤ T) (hb : ∀ s ∈ Icc 0 T, ‖f s‖ ≤ C) :
    ‖held S u f t‖ ≤ max ‖u‖ C := by
  by_cases h0 : S.a 0 ≤ t
  · obtain ⟨k, hk⟩ := (S.holding_exists h0).exists
    rw [held_active S u f hk]
    exact (hb _ (sample_mem_history S (hk.1.trans ht))).trans (le_max_right ..)
  · rw [held_before S u f (lt_of_not_ge h0)]
    exact le_max_left ..

theorem held_memLp_on {T : ℝ} (hc : ContinuousOn f (Icc 0 T)) (p : ℝ≥0∞) :
    MemLp (held S u f) p (volume.restrict (Icc 0 T)) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  apply MemLp.of_bound (held_measurable S u f).aestronglyMeasurable (max ‖u‖ C)
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc (a := (0:ℝ)) (b := T))]
    with t ht using held_norm_le S u f ht.2 hC
end Channel

theorem rhs_eqOn (S : Timing) (u : State) {x y : Path} {T : ℝ} (he : EqOn x y (Icc 0 T)) :
    EqOn (rhs S u x) (rhs S u y) (Icc 0 T) := by
  intro t ht
  have he' : EqOn x y (Icc 0 t) := he.mono (Icc_subset_Icc_right ht.2)
  dsimp only [rhs, heldPair]
  rw [he ht, held_causal S.one u.1 (fun s hs => congrArg Prod.fst (he' hs)),
    held_causal S.two u.2 (fun s hs => congrArg Prod.snd (he' hs))]

/-- Compact-time continuity gives every local exponent, including infinity. -/
theorem memLp_on_of_continuousOn {E : Type*} [NormedAddCommGroup E] {f : ℝ → E}
    {T : ℝ} (hc : ContinuousOn f (Icc 0 T)) (p : ℝ≥0∞) :
    MemLp f p (volume.restrict (Icc 0 T)) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  apply MemLp.of_bound (hc.aestronglyMeasurable measurableSet_Icc) C
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc (a := (0:ℝ)) (b := T))]
    with t ht using hC t ht

theorem heldPair_memLp_on (S : Timing) (u : State) (x : Path) {T : ℝ}
    (hc : ContinuousOn x (Icc 0 T)) (p : ℝ≥0∞) :
    MemLp (heldPair S u x) p (volume.restrict (Icc 0 T)) :=
  memLp_prod_iff.mpr ⟨held_memLp_on _ _ _ hc.fst p, held_memLp_on _ _ _ hc.snd p⟩

private theorem continuous_plant_pair : Continuous (fun z : State × State => plant z.1 z.2) := by
  unfold plant
  fun_prop

theorem rhs_measurable_restrict (S : Timing) (u : State) (x : Path) {T : ℝ}
    (hc : ContinuousOn x (Icc 0 T)) : Measurable (fun t : Icc 0 T => rhs S u x t) := by
  have hx : Measurable (fun t : Icc 0 T => x t) :=
    (continuousOn_iff_continuous_domRestrict.mp hc).measurable
  have hv : Measurable (heldPair S u x) :=
    (held_measurable S.one _ _).prodMk (held_measurable S.two _ _)
  exact continuous_plant_pair.measurable.comp (hx.prodMk (hv.comp measurable_subtype_coe))

/-- A pointwise (not merely essential) compact-time bound, including the jump times. -/
theorem rhs_bounded_on (S : Timing) (u : State) (x : Path) {T : ℝ}
    (hc : ContinuousOn x (Icc 0 T)) : ∃ B : ℝ, ∀ t ∈ Icc 0 T, ‖rhs S u x t‖ ≤ B := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : State × State) (max ‖u‖ C)).exists_bound_of_continuousOn
    continuous_plant_pair.continuousOn
  refine ⟨B, fun t ht => hB (x t, heldPair S u x t) ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_mk]
  apply max_le ((hC _ ht).trans (le_max_right ..))
  rw [heldPair, Prod.norm_mk]
  apply max_le
  · exact (held_norm_le S.one u.1 _ ht.2 (fun s hs => (norm_fst_le (x s)).trans (hC s hs))).trans
      (max_le_max_right C (norm_fst_le u))
  · exact (held_norm_le S.two u.2 _ ht.2 (fun s hs => (norm_snd_le (x s)).trans (hC s hs))).trans
      (max_le_max_right C (norm_snd_le u))

theorem rhs_memLp_on (S : Timing) (u : State) (x : Path) {T : ℝ}
    (hc : ContinuousOn x (Icc 0 T)) (p : ℝ≥0∞) :
    MemLp (rhs S u x) p (volume.restrict (Icc 0 T)) := by
  have hx := memLp_on_of_continuousOn hc p
  have hv := heldPair_memLp_on S u x hc p
  apply memLp_prod_iff.mpr
  exact ⟨((hx.fst.const_mul (-2)).sub hx.snd).sub hv.fst,
    ((hx.fst.const_mul (14/5)).add (hx.snd.const_mul 4)).sub (hv.snd.const_mul (23/5))⟩

theorem rhs_integrable_on (S : Timing) (u : State) (x : Path) {T : ℝ} (hT : 0 ≤ T)
    (hc : ContinuousOn x (Icc 0 T)) : IntervalIntegrable (rhs S u x) volume 0 T :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr
    (memLp_one_iff_integrable.mp (rhs_memLp_on S u x hc 1))

private theorem loc2_of_pair {f : Path}
    (h : ∀ T : ℝ, 0 ≤ T → MemLp f 2 (volume.restrict (Icc 0 T))) :
    Loc2 (fun t => (f t).1) ∧ Loc2 (fun t => (f t).2) :=
  ⟨fun T ht => (h T ht).fst, fun T ht => (h T ht).snd⟩

theorem rhs_loc2 (S : Timing) (u : State) (x : Path) (hc : ContinuousOn x (Ici 0)) :
    Loc2 (fun t => (rhs S u x t).1) ∧ Loc2 (fun t => (rhs S u x t).2) :=
  loc2_of_pair fun _ _ => rhs_memLp_on S u x (hc.mono Icc_subset_Ici_self) 2

theorem wt_memLp_on (T : ℝ) (p : ℝ≥0∞) : MemLp wt p (volume.restrict (Icc 0 T)) :=
  memLp_on_of_continuousOn (show Continuous wt from by unfold wt; fun_prop).continuousOn p

theorem xw_loc2 (x : Path) (hc : ContinuousOn x (Ici 0)) :
    Loc2 (fun t => (xw x t).1) ∧ Loc2 (fun t => (xw x t).2) := by
  apply loc2_of_pair
  intro T _
  exact (memLp_on_of_continuousOn (hc.mono Icc_subset_Ici_self) 2).smul (wt_memLp_on T ⊤)

theorem yw_loc2 (S : Timing) (u : State) (x : Path) (hc : ContinuousOn x (Ici 0)) :
    Loc2 (fun t => (yw S u x t).1) ∧ Loc2 (fun t => (yw S u x t).2) := by
  apply loc2_of_pair
  intro T _
  exact (rhs_memLp_on S u x (hc.mono Icc_subset_Ici_self) 2).smul (wt_memLp_on T ⊤)

theorem vw_loc2 (S : Timing) (u : State) (x : Path) (hc : ContinuousOn x (Ici 0)) :
    Loc2 (fun t => (vw S u x t).1) ∧ Loc2 (fun t => (vw S u x t).2) := by
  apply loc2_of_pair
  intro T _
  have h : ContinuousOn x (Icc 0 T) := hc.mono Icc_subset_Ici_self
  exact ((heldPair_memLp_on S u x h 2).sub (memLp_on_of_continuousOn h 2)).smul (wt_memLp_on T ⊤)

end JFI180
