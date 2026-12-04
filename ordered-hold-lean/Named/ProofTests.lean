import Named.LemmaTwo
import Named.Extremal
import WeightedAB.Ties

open Set MeasureTheory Filter
open scoped Topology
noncomputable section
namespace JFID.ProofTests

/-! Clients on the physical open cell. In particular no continuous representative
is supplied to the packing inequality. -/

def singular (t : ℝ) : ℝ := t ^ (-(1/2) : ℝ)

theorem singular_open : IntegrableOn singular (Ioo 0 1) ∧ AntitoneOn singular (Ioo 0 1) := by
  constructor
  · exact (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr (by norm_num)
  · intro x hx y _ hxy
    exact Real.rpow_le_rpow_of_nonpos hx.1 hxy (by norm_num)

theorem singular_blowup : Tendsto singular (𝓝[>] 0) atTop :=
  tendsto_rpow_neg_nhdsGT_zero (by norm_num)

/-- Even changing the endpoint values cannot make this template continuous. -/
theorem singular_no_extension (g : ℝ → ℝ) (he : EqOn g singular (Ioo 0 1)) :
    ¬ ContinuousOn g (Icc 0 1) := by
  intro hc
  have ht := ((hc 0 (show (0:ℝ) ∈ Icc 0 1 by norm_num)).mono Ioo_subset_Icc_self).tendsto
  have hs := ht.congr' (eventually_mem_nhdsWithin.mono he)
  rw [nhdsWithin_Ioo_eq_nhdsGT zero_lt_one] at hs
  exact not_tendsto_nhds_of_tendsto_atTop singular_blowup _ hs

/-- Unbounded locally finite clock with mesh tending to zero. -/
def sqrtClock : Partition 1 where
  node k := Real.sqrt k
  zero := by simp
  inc := fun i j hij => Real.sqrt_lt_sqrt (by positivity) (Nat.cast_lt.mpr hij)
  gap k := by
    push_cast
    have h₀ := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) k)
    have h₁ := Real.sq_sqrt (show 0 ≤ (k:ℝ)+1 by positivity)
    by_contra! h
    have hlt : Real.sqrt k + 1 < Real.sqrt ((k:ℝ)+1) := by linarith
    nlinarith [mul_self_lt_mul_self (show 0 ≤ Real.sqrt k + 1 by positivity) hlt,
      Real.sqrt_nonneg (k:ℝ)]
  cofinal := Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop

theorem sqrtClock_widths : Tendsto (fun k => sqrtClock.node (k+1) - sqrtClock.node k) atTop (𝓝 0) := by
  have ht := sqrtClock.cofinal
  have hs : Tendsto (fun k => sqrtClock.node (k+1) + sqrtClock.node k) atTop atTop :=
    tendsto_atTop_mono (fun k => le_add_of_nonneg_left (Real.sqrt_nonneg _)) ht
  apply (tendsto_inv_atTop_zero.comp hs).congr
  intro k
  change (Real.sqrt ((k+1:ℕ):ℝ) + Real.sqrt k)⁻¹ = _
  dsimp [sqrtClock]
  push_cast
  have h₀ := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) k)
  have h₁ := Real.sq_sqrt (show 0 ≤ (k:ℝ)+1 by positivity)
  have hp : 0 < Real.sqrt ((k:ℝ)+1) + Real.sqrt k := by positivity
  field_simp
  nlinarith

theorem singular_packing (P : Partition 1) {L α : ℝ} (hL : 0 ≤ L) (ha : 0 ≤ α) :
    IntervalIntegrable (fun v => Real.exp (α*(L-v))*P.fill zero_lt_one singular v) volume 0 L ∧
    IntervalIntegrable (fun v => Real.exp (α*(L-v))*singular (JFI.phase 1 v)) volume 0 L ∧
    (∫ v in 0..L, Real.exp (α*(L-v))*P.fill zero_lt_one singular v) ≤
      ∫ v in 0..L, Real.exp (α*(L-v))*singular (JFI.phase 1 v) :=
  lemmaTwo zero_lt_one P singular singular_open.1 singular_open.2 hL ha

theorem singular_sqrtClock {L α : ℝ} (hL : 0 ≤ L) (ha : 0 ≤ α) :
    (∫ v in 0..L, Real.exp (α*(L-v))*sqrtClock.fill zero_lt_one singular v) ≤
      ∫ v in 0..L, Real.exp (α*(L-v))*singular (JFI.phase 1 v) :=
  (singular_packing sqrtClock hL ha).2.2

/-- The exact side of the jump matters; the closed upper corner is deliberately excluded. -/
theorem kernel_threshold {u w : ℝ} (hu : u ∈ Ioo 0 1) (hw : w ∈ Ioo 0 1) :
    kernel 1 0 0 u w = if 1 ≤ u+w then 1 else 0 := by
  simp only [kernel, add_zero, div_one, zero_mul, Real.exp_zero, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, mul_one]
  split_ifs with h
  · rw [(Nat.floor_eq_iff' one_ne_zero).mpr (by push_cast; exact ⟨h, by linarith [hu.2, hw.2]⟩)]
    norm_num
  · rw [Nat.floor_eq_zero.mpr (lt_of_not_ge h)]; norm_num

theorem kernel_jump : kernel 1 0 0 (1/2) (1/4) = 0 ∧ kernel 1 0 0 (1/2) (1/2) = 1 ∧
    kernel 1 0 0 (1/2) (3/4) = 1 := by
  norm_num [kernel_threshold, mem_Ioo]

theorem kernel_left_jump : Tendsto (kernel 1 0 0 (1/2)) (𝓝[<] (1/2)) (𝓝 0) ∧
    kernel 1 0 0 (1/2) (1/2) = 1 := by
  refine ⟨tendsto_const_nhds.congr' ?_, kernel_jump.2.1⟩
  filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ) < 1/2 by norm_num)] with w hw
  rw [kernel_threshold (by norm_num) ⟨hw.1, by linarith [hw.2]⟩, if_neg (by linarith [hw.2])]

/-! A negative quadratic form on L² itself, not just an indefinite matrix
of point evaluations (which would not test equivalence modulo null sets). -/

private abbrev unitK := cellK (h := 1) zero_lt_one (d := 0) le_rfl (α := 0) le_rfl

private def pulse (a b : ℝ) : CellSpace 1 :=
  indicatorConstLp 2 (μ := μ 1) (s := Ioo a b) measurableSet_Ioo (measure_ne_top _ _) (1 : ℝ)

/-- On a constant rectangle, the pairing of the two pulses is its signed area. -/
private theorem pulse_pair {a b c d z : ℝ} (hz : ∀ u ∈ Ioo a b, ∀ w ∈ Ioo c d,
    kernel 1 0 0 u w = z) : inner ℝ (pulse a b) (unitK (pulse c d)) =
    (μ 1).real (Ioo a b) * ((μ 1).real (Ioo c d) * z) := by
  rw [pulse, L2.inner_indicatorConstLp_one]
  calc
    _ = ∫ _ in Ioo a b, ((μ 1).real (Ioo c d) * z) ∂μ 1 := by
      apply setIntegral_congr_ae measurableSet_Ioo
      filter_upwards [cellK_acts zero_lt_one le_rfl le_rfl (pulse c d)] with u hu hu'
      rw [hu]
      have he : ⇑(pulse c d) =ᵐ[μ 1] (Ioo c d).indicator (fun _ => (1 : ℝ)) := indicatorConstLp_coeFn
      calc
        _ = ∫ w, (Ioo c d).indicator (fun _ => z) w ∂μ 1 := by
          apply integral_congr_ae
          filter_upwards [he] with w hw
          rw [hw]
          by_cases hm : w ∈ Ioo c d
          · simp [hm, hz u hu' w hm]
          · simp [hm]
        _ = _ := by rw [integral_indicator measurableSet_Ioo, setIntegral_const, smul_eq_mul]
    _ = _ := by rw [setIntegral_const, smul_eq_mul]

private theorem unit_area {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a ≤ b) :
    (μ 1).real (Ioo a b) = b-a := by
  rw [measureReal_def, μ, Measure.restrict_apply measurableSet_Ioo,
    inter_eq_left.mpr (Ioo_subset_Ioo ha hb), Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]

def signedStep := pulse (1/4) (3/8) - pulse (3/4) (7/8)

/-- The four rectangle weights are 0,1,1,1; the two cross terms have negative sign. -/
theorem kernel_negative_step : inner ℝ signedStep
    (cellK (h := 1) zero_lt_one (d := 0) le_rfl (α := 0) le_rfl signedStep) = -(1/64) := by
  simp only [signedStep, map_sub, inner_sub_left, inner_sub_right]
  have lo {u : ℝ} (h : u ∈ Ioo (1/4) (3/8)) : u ∈ Ioo 0 1 := ⟨by linarith [h.1], by linarith [h.2]⟩
  have hi {u : ℝ} (h : u ∈ Ioo (3/4) (7/8)) : u ∈ Ioo 0 1 := ⟨by linarith [h.1], by linarith [h.2]⟩
  rw [pulse_pair (z := 0) (fun _ hu _ hw => (kernel_threshold (lo hu) (lo hw)).trans
        (if_neg (by linarith [hu.2, hw.2]))),
      pulse_pair (z := 1) (fun _ hu _ hw => (kernel_threshold (lo hu) (hi hw)).trans
        (if_pos (by linarith [hu.1, hw.1]))),
      pulse_pair (z := 1) (fun _ hu _ hw => (kernel_threshold (hi hu) (lo hw)).trans
        (if_pos (by linarith [hu.1, hw.1]))),
      pulse_pair (z := 1) (fun _ hu _ hw => (kernel_threshold (hi hu) (hi hw)).trans
        (if_pos (by linarith [hu.1, hw.1])))]
  norm_num [unit_area]

theorem cellK_not_positive : ¬ (cellK (h := 1) zero_lt_one (d := 0) le_rfl (α := 0) le_rfl).IsPositive := by
  intro hp
  have h := hp.inner_nonneg_right signedStep
  rw [kernel_negative_step] at h
  norm_num at h

/-- Two genuinely independent scalar inputs, observed in the signed vector output. -/
theorem two_channel_action {h d α : ℝ} (hh : 0 < h) (hd : 0 ≤ d) (ha : 0 ≤ α)
    (S : JFI.Schedule h d) (x : VecHalfL2 2) : ∀ᵐ t ∂volume.restrict (Ici 0),
    ∀ i : Fin 2, vecLink 2 hh hd ha S x t i =
      JFIWeighted.weightedHalfLink hh hd ha S (vecChannelsEquiv 2 x i) t := by
  apply ae_all_iff.mpr
  intro i
  filter_upwards [vec_protocol hh hd ha S x,
    JFIWeighted.half_protocol hh hd ha S (vecChannelsEquiv 2 x i)] with t hv hs
  by_cases ht : t < S.a 0
  · rw [hv.1 ht, hs.1 ht]; rfl
  obtain ⟨k, hk⟩ := (S.holding_exists (le_of_not_gt ht)).exists
  rw [hv.2 k hk, hs.2 k hk]
  change -((∫ v in S.s k..t, Real.exp (α*(t-v)) • x v) i) = _
  congr 1
  have hat := (S.after k).trans hk.1
  have hμ := Measure.restrict_mono_set volume (show Ioc (S.s k) t ⊆ Ici 0 from
    fun _ hw => (S.s0.trans (S.inc.monotone (Nat.zero_le k))).trans hw.1.le)
  have hx := (intervalIntegrable_iff_integrableOn_Ioc_of_le hat).mpr
    (((Lp.memLp x).mono_measure hμ).integrable (by norm_num))
  let p : JFI.PacketVector 2 →L[ℝ] ℝ := EuclideanSpace.proj i
  change p (∫ v in S.s k..t, Real.exp (α*(t-v)) • x v) = _
  rw [← p.intervalIntegral_comp_comm (hx.continuousOn_smul (by fun_prop))]
  apply intervalIntegral.integral_congr_ae_restrict
  rw [uIoc_of_le hat]
  filter_upwards [(vecChannelsEquiv_ae x i).filter_mono (ae_mono hμ)] with v he
  rw [he]; rfl

/-- Same maximizer in the original timing class, not a supremum over per-channel clocks. -/
theorem two_channel_greatest {h d α l δ H : ℝ} (hl : 0 < l) (hlh : l ≤ h)
    (hδ : 0 ≤ δ) (hδd : δ ≤ d) (hH : h+d ≤ H) (ha : 0 ≤ α) :
    let hh := hl.trans_le hlh
    let hd := hδ.trans hδd
    (∀ S, ‖vecLink 2 hh hd ha S‖ = ‖JFIWeighted.weightedHalfLink hh hd ha S‖) ∧
      IsGreatest ((fun S => ‖vecLink 2 hh hd ha S‖) '' {S | JFI.Original l δ H S})
        ‖JFIWeighted.weightedHalfLink hh hd ha (JFI.uniform h d hh hd)‖ := by
  obtain ⟨_, _, _, _, _, _, _, hv⟩ := theoremOne hl hlh hδ hδd hH ha
  exact hv 2 (by decide)

/-- Six simultaneous arrivals: on the first nonempty hold the lower integral
endpoint is the *last* sample, not the first application or the first sample. -/
theorem two_channel_ties {α : ℝ} (ha : 0 ≤ α) (x : VecHalfL2 2) :
    let T := vecLink 2 zero_lt_one (by norm_num) ha JFIWeighted.ties
    ∀ᵐ t ∂volume.restrict (Ici 0), (t < 5/2 → T x t = 0) ∧
      (t ∈ Ico (5/2) (27/10) → T x t = -(∫ v in (9/4)..t, Real.exp (α*(t-v)) • x v)) := by
  filter_upwards [vec_protocol zero_lt_one (by norm_num) ha JFIWeighted.ties x] with t ht
  constructor
  · simpa only [JFIWeighted.ties_first_six 0 (by decide)] using ht.1
  · simpa only [show (5+1:ℕ) = 6 by decide, JFIWeighted.ties_first_six 5 (by decide), JFIWeighted.ties_seventh,
      show JFIWeighted.ties.s 5 = 9/4 by norm_num [JFIWeighted.ties]] using ht.2 5

end JFID.ProofTests
