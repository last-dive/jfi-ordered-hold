import Phase2.Regular

open Set MeasureTheory
noncomputable section
namespace JFI180

variable {S : Timing} {x0 u : State} {x : Path} {h d' : ℝ}

/-- A packet's true source time is in the physical history. Subtract the two
    integral equations there and at `t`; the window is left-open even at ties. -/
theorem sample_sub_window (sol : Solution S x0 u x) (P : JFI.Schedule h d')
    {k : ℕ} {t : ℝ} (hk : t ∈ Ico (P.a k) (P.a (k+1))) :
    IntegrableOn (rhs S u x) (P.window t) ∧
    x (P.s k) - x t = -(∫ v in P.window t, rhs S u x v) := by
  obtain ⟨hs, hst⟩ := sample_mem_history P hk.1
  have ht := hs.trans hst
  have i0 := rhs_integrable_on S u x ht (sol.1.mono Icc_subset_Ici_self)
  have is0 := rhs_integrable_on S u x hs (sol.1.mono Icc_subset_Ici_self)
  have ist := is0.symm.trans i0
  rw [P.window_holding k hk]
  refine ⟨ist.1, ?_⟩
  rw [← intervalIntegral.integral_of_le hst, sol.2 _ hs, sol.2 _ ht,
    ← intervalIntegral.integral_add_adjacent_intervals is0 ist]
  abel

/-- After delivery, the held first coordinate minus the actual first coordinate
    is the *negative*, unweighted first-channel window output. -/
theorem held_one_sub (sol : Solution S x0 u x) {t : ℝ} (ha : S.one.a 0 ≤ t) :
    held S.one u.1 (fun v => (x v).1) t - (x t).1 =
      -S.one.output (fun v => (rhs S u x v).1) t := by
  obtain ⟨k, hk⟩ := (S.one.holding_exists ha).exists
  obtain ⟨hi, he⟩ := sample_sub_window sol S.one hk
  rw [held_active _ _ _ hk, JFI.Schedule.output, ← fst_integral hi]
  exact congrArg Prod.fst he

theorem held_two_sub (sol : Solution S x0 u x) {t : ℝ} (ha : S.two.a 0 ≤ t) :
    held S.two u.2 (fun v => (x v).2) t - (x t).2 =
      -S.two.output (fun v => (rhs S u x v).2) t := by
  obtain ⟨k, hk⟩ := (S.two.holding_exists ha).exists
  obtain ⟨hi, he⟩ := sample_sub_window sol S.two hk
  rw [held_active _ _ _ hk, JFI.Schedule.output, ← snd_integral hi]
  exact congrArg Prod.snd he

private theorem square_split (P : JFI.Schedule h d') (b : ℝ) (f q : ℝ → ℝ) (t : ℝ)
    (active : P.a 0 ≤ t → held P b f t - f t = -P.output q t) :
    (wt t * (held P b f t - f t))^2 =
      (wt t * P.output q t)^2 + (startup P b f t)^2 := by
  rcases lt_or_ge t (P.a 0) with hb | ha
  · simp [held_before P b f hb, startup, hb, JFI.Schedule.output, P.window_before hb]
  · simp [active ha, startup, not_lt.mpr ha]

theorem error_one (sol : Solution S x0 u x) {t : ℝ} (_ht : 0 ≤ t) :
    (vw S u x t).1^2 = (wt t * S.one.output (fun v => (rhs S u x v).1) t)^2 +
      (startup S.one u.1 (fun v => (x v).1) t)^2 :=
  square_split _ _ _ _ _ (held_one_sub sol)

theorem error_two (sol : Solution S x0 u x) {t : ℝ} (_ht : 0 ≤ t) :
    (vw S u x t).2^2 = (wt t * S.two.output (fun v => (rhs S u x v).2) t)^2 +
      (startup S.two u.2 (fun v => (x v).2) t)^2 :=
  square_split _ _ _ _ _ (held_two_sub sol)

/-- The startup square is a continuous expression cut off on the measurable
    strict pre-delivery interval. No continuity through delivery is needed. -/
theorem startup_intervalIntegrable (P : JFI.Schedule h d') (b : ℝ) (f : ℝ → ℝ)
    {T : ℝ} (hT : 0 ≤ T) (hc : ContinuousOn f (Icc 0 T)) :
    IntervalIntegrable (fun t => (startup P b f t)^2) volume 0 T := by
  have hw : Continuous wt := by unfold wt; fun_prop
  have hcont : ContinuousOn (fun t => (wt t * (b - f t))^2) (Icc 0 T) :=
    (hw.continuousOn.mul (continuousOn_const.sub hc)).pow 2
  apply (intervalIntegrable_iff_integrableOn_Icc_of_le hT).2
  apply ((hcont.integrableOn_Icc).indicator (measurableSet_Iio (a := P.a 0))).congr_fun _ measurableSet_Icc
  intro t _
  by_cases hbefore : t < P.a 0 <;> simp [indicator, mem_Iio, startup, hbefore]

private theorem weighted_output_integrable {e v a : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (he : MemLp e 2 (volume.restrict (Icc 0 T)))
    (ha : IntervalIntegrable (fun t => (a t)^2) volume 0 T)
    (hs : ∀ t, 0 ≤ t → (e t)^2 = (v t)^2 + (a t)^2) :
    IntervalIntegrable (fun t => (v t)^2) volume 0 T := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hT] at ha ⊢
  exact IntegrableOn.congr_fun (he.integrable_sq.sub ha) (fun t ht => by
    change (e t)^2 - (a t)^2 = (v t)^2
    rw [hs t ht.1]; ring) measurableSet_Icc

theorem output_one_intervalIntegrable (sol : Solution S x0 u x) {T : ℝ} (hT : 0 ≤ T) :
    IntervalIntegrable (fun t => (wt t * S.one.output (fun v => (rhs S u x v).1) t)^2)
      volume 0 T :=
  weighted_output_integrable hT ((vw_loc2 S u x sol.1).1 T hT)
    (startup_intervalIntegrable S.one u.1 _ hT (sol.1.fst.mono Icc_subset_Ici_self))
    (fun _ ht => error_one sol ht)

theorem output_two_intervalIntegrable (sol : Solution S x0 u x) {T : ℝ} (hT : 0 ≤ T) :
    IntervalIntegrable (fun t => (wt t * S.two.output (fun v => (rhs S u x v).2) t)^2)
      volume 0 T :=
  weighted_output_integrable hT ((vw_loc2 S u x sol.1).2 T hT)
    (startup_intervalIntegrable S.two u.2 _ hT (sol.1.snd.mono Icc_subset_Ici_self))
    (fun _ ht => error_two sol ht)

end JFI180
