import Riccati.Main

open Set MeasureTheory Filter JFIWeighted JFIC
open scoped Topology
noncomputable section
namespace CClient

/-- The equation tested against each candidate uses only its scalar parameter;
only the conclusion of uniqueness refers to the physical operator. -/
theorem physical_parameter {h d α : ℝ} (hh : 0 < h) (hd : 0 ≤ d) (ha : 0 < α) :
    let p := ‖weightedHalfLink hh hd ha.le (JFI.uniform h d hh hd)‖⁻¹
    let m := ⌊d / h⌋₊
    let r := d - (m : ℝ) * h
    let c := h - r
    let T := fun q : ℝ => ∫ w in Ioi (1 : ℝ), (2*α*w + q*(1+w^2))⁻¹
    let solves := fun q => if d = 0 then T q = h/2 else
      max r c / 2 < T q ∧ ratio α q r - (ratio α q c)⁻¹ =
        Real.exp (α*d) / ∑ j ∈ Finset.range (m+1), Real.exp (α*((j:ℝ)*h))
    0 < p ∧ IntegrableOn (fun w => (2*α*w + p*(1+w^2))⁻¹) (Ioi (1 : ℝ)) ∧
      solves p ∧ ∀ q, 0 < q → solves q → q = p := by
  obtain ⟨_, ⟨hp, eqn⟩, unique⟩ := phaseC hh hd ha
  exact ⟨hp, density_integrableOn_Ioi ha hp, eqn, fun q hq eq => unique q ⟨hq, eq⟩⟩

/-- A scalar candidate from either literal equation gives an attained maximum,
not just a bound. The maximizing uniform schedule is in the original class. -/
theorem family_max {h d l δ H α q : ℝ} (hl : 0 < l) (hlh : l ≤ h) (hδ : 0 ≤ δ)
    (hδd : δ ≤ d) (hH : h+d ≤ H) (ha : 0 < α) (hq : 0 < q)
    (eqn : let m := ⌊d / h⌋₊; let r := d - (m : ℝ)*h; let c := h-r
           if d = 0 then (∫ w in Ioi (1 : ℝ), (2*α*w + q*(1+w^2))⁻¹) = h/2 else
           max r c / 2 < pole α q ∧ ratio α q r - (ratio α q c)⁻¹ =
             Real.exp (α*d) / ∑ j ∈ Finset.range (m+1), Real.exp (α*((j:ℝ)*h))) :
    let hh := hl.trans_le hlh; let hd := hδ.trans hδd; let U := JFI.uniform h d hh hd
    let A := {S : JFI.Schedule h d | JFI.Original l δ H S}
    U ∈ A ∧ ‖weightedHalfLink hh hd ha.le U‖ = q⁻¹ ∧
      IsGreatest ((fun S => ‖weightedHalfLink hh hd ha.le S‖) '' A) q⁻¹ := by
  have root : Root h d α q := ⟨hq, eqn⟩
  have B := phaseB hl hlh hδ hδd hH ha.le
  have C := family_value hl hlh hδ hδd hH ha root
  exact ⟨B.1, B.2.2.unique C, C⟩

/-- Identify the time chart's initial value, physical-time ODE and one-sided
blowup with the very same integral that occurs in the root equation. -/
theorem flow {α p : ℝ} (ha : 0 < α) (hp : 0 < p) :
    let T := ∫ w in Ioi (1 : ℝ), (2*α*w + p*(1+w^2))⁻¹
    let ρ := fun t => (recipAt α p t)⁻¹
    ρ 0 = 1 ∧ (∀ t ∈ Ico 0 T, HasDerivWithinAt ρ (2*α*ρ t + p*(1+(ρ t)^2)) (Icc 0 T) t) ∧
      Tendsto ρ (𝓝[<] T) atTop := by
  change _ ∧ (∀ t ∈ Ico 0 (pole α p), HasDerivWithinAt _ _ (Icc 0 (pole α p)) t) ∧
    Tendsto _ (𝓝[<] (pole α p)) atTop
  rw [pole_eq_travel ha hp]
  exact ⟨by simp [branch_recip_zero ha hp], fun _ ht => physical_hasDerivWithinAt ha hp ht,
    physical_tendsto_atTop ha hp⟩

theorem unit_gain :
    ‖weightedHalfLink (h := 1) (d := 0) (α := 1) (by norm_num) (by norm_num) (by norm_num)
      (JFI.uniform 1 0 (by norm_num) (by norm_num))‖ = 1 := by
  have H := physical_parameter (h := 1) (d := 0) (α := 1) (by norm_num) (by norm_num) (by norm_num)
  have diag : pole 1 1 = 1/2 := by simpa using pole_diag (α := 1) zero_lt_one
  have eq := H.2.2.2 1 zero_lt_one (by simpa only [↓reduceIte, pole, density] using diag)
  simpa using congrArg Inv.inv eq.symm

theorem unit_pole :
    let p := ‖weightedHalfLink (h := 1) (d := 0) (α := 1) (by norm_num) (by norm_num) (by norm_num)
      (JFI.uniform 1 0 (by norm_num) (by norm_num))‖⁻¹
    p = 1 ∧ pole 1 p = 1/2 ∧ ¬ max (remLen 1 0) (cut 1 0) / 2 < pole 1 p := by
  simp only [unit_gain, inv_one]
  have ht := pole_diag (α := 1) zero_lt_one
  norm_num [ht, cut, remLen, JFI.turns]

/-- For a full period of delay the short segment has length zero, but
we must still use the matching equation, not the zero-delay pole equality. -/
theorem full_period :
    let p := ‖weightedHalfLink (h := 1) (d := 1) (α := 1) (by norm_num) (by norm_num) (by norm_num)
      (JFI.uniform 1 1 (by norm_num) (by norm_num))‖⁻¹
    remLen 1 1 = 0 ∧ 1/2 < pole 1 p ∧ ratio 1 p 1 = 1 + Real.exp 1 := by
  let p := (gain (h := 1) (d := 1) (α := 1) (by norm_num) (by norm_num) (by norm_num))⁻¹
  obtain ⟨hp, eq⟩ : Root 1 1 1 p := (phaseC (by norm_num) (by norm_num) (by norm_num)).2.1
  norm_num [remLen, cut, JFI.turns, E, Q, Finset.sum_range_succ, ratio_at_zero zero_lt_one hp] at eq
  refine ⟨by norm_num [remLen, JFI.turns], eq.1, ?_⟩
  change ratio 1 p 1 = _
  have hpos : 0 < 1 + Real.exp 1 := by positivity
  have hinv : (ratio 1 p 1)⁻¹ = (1 + Real.exp 1)⁻¹ := calc
    _ = 1 - Real.exp 1 / (1 + Real.exp 1) := by linarith [eq.2]
    _ = _ := by field_simp [hpos.ne']; ring
  simpa using congrArg Inv.inv hinv

theorem split_period :
    let p := ‖weightedHalfLink (h := 1) (d := 5/4) (α := 1) (by norm_num) (by norm_num) (by norm_num)
      (JFI.uniform 1 (5/4) (by norm_num) (by norm_num))‖⁻¹
    remLen 1 (5/4) = 1/4 ∧ cut 1 (5/4) = 3/4 ∧ E 1 (5/4) 1 = Real.exp (5/4)/(1+Real.exp 1) ∧
      3/8 < pole 1 p ∧ ratio 1 p (1/4) - (ratio 1 p (3/4))⁻¹ = Real.exp (5/4)/(1+Real.exp 1) := by
  have eq := (phaseC (h := 1) (d := 5/4) (α := 1) (by norm_num) (by norm_num) (by norm_num)).2.1.2
  norm_num [remLen, cut, JFI.turns, E, Q, Finset.sum_range_succ] at eq ⊢
  exact eq

/-- The diagonal is genuinely crossed as αh varies, for the actual norm. -/
theorem zero_delay_sides {h α : ℝ} (hh : 0 < h) (ha : 0 < α) :
    let p := ‖weightedHalfLink hh (d := 0) le_rfl ha.le (JFI.uniform h 0 hh le_rfl)‖⁻¹
    (α*h < 1 → α < p) ∧ (1 < α*h → p < α) := by
  let p := (gain hh (d := 0) le_rfl ha.le)⁻¹
  obtain ⟨hp, eq⟩ : Root h 0 α p := (phaseC hh le_rfl ha).2.1
  have ht : pole α p = h/2 := by simpa using eq
  have hd := pole_diag ha
  rw [pole_eq_travel ha hp] at ht
  rw [pole_eq_travel ha ha] at hd
  change (α*h < 1 → α < p) ∧ (1 < α*h → p < α)
  have anti := (travel_zero_strictAnti ha).antitoneOn
  have hmul : travel α α 0 * (2*α) = 1 := (eq_div_iff (by positivity)).mp hd
  constructor <;> intro side <;> by_contra! rev
  · have cmp : travel α α 0 ≤ h/2 := ht ▸ anti hp ha rev
    nlinarith [mul_le_mul_of_nonneg_right cmp ha.le]
  · have cmp : h/2 ≤ travel α α 0 := ht ▸ anti ha hp rev
    nlinarith [mul_le_mul_of_nonneg_right cmp ha.le]

end CClient

#print axioms CClient.physical_parameter
#print axioms CClient.family_max
#print axioms CClient.flow
#print axioms CClient.unit_gain
#print axioms CClient.unit_pole
#print axioms CClient.full_period
#print axioms CClient.split_period
#print axioms CClient.zero_delay_sides
#print axioms JFIC.gain_profile
#print axioms JFIC.profile_root
#print axioms JFIC.root_unique
#print axioms JFIC.pole_eq_travel
#print axioms JFIC.phaseC
#print axioms JFIC.family_value
#print axioms JFIC.physical_tendsto_atTop
#print axioms JFIC.physical_hasDerivWithinAt
#print axioms JFIC.density_integrableOn_Ioi
#print axioms JFIC.pole_diag
#print axioms JFIWeighted.phaseA
#print axioms JFIWeighted.phaseB
