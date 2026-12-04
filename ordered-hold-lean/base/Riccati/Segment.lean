import Riccati.Branch

open Set MeasureTheory Filter
noncomputable section
namespace JFIC

private theorem denom_pos {α p y : ℝ} (ha : 0≤α) (hp : 0<p) (hy : 0≤y) :
    0 < 2*α*y + p*(1+y^2) := by positivity

/-- Separate the reflected first-order system in the reciprocal chart. Only the
right half of the profile must be positive; the left endpoint may vanish.
This identity also covers a segment of zero length when its endpoint is positive. -/
theorem segment_time {α p a b : ℝ} {f : ℝ → ℝ} (ha : 0<α) (hp : 0<p) (hab : a≤b)
    (hc : ContinuousOn f (Icc a b)) (hm : MonotoneOn f (Icc a b))
    (hn : ∀ x ∈ Icc a b, 0≤f x) (hpos : ∀ x ∈ Icc ((a+b)/2) b, 0<f x)
    (ode : Reflects f α p a b) : travel α p (f a / f b) = (b-a)/2 := by
  let z := (a+b)/2
  have az : a ≤ z := by dsimp [z]; linarith
  have zb : z ≤ b := by dsimp [z]; linarith
  let Y := fun x => f (a+b-x) / f x
  have right {x : ℝ} (hx : x ∈ Icc z b) : x ∈ Icc a b := ⟨az.trans hx.1,hx.2⟩
  have refl {x : ℝ} (hx : x ∈ Icc z b) : a+b-x ∈ Icc a b := by
    constructor <;> linarith [hx.1, hx.2]
  have mem {x : ℝ} (hx : x ∈ Icc z b) : Y x ∈ Icc 0 1 := by
    refine ⟨div_nonneg (hn _ (refl hx)) (hpos x hx).le, (div_le_one (hpos x hx)).mpr ?_⟩
    apply hm (refl hx) (right hx)
    dsimp [z] at hx; linarith [hx.1]
  have yc : ContinuousOn Y (Icc z b) :=
    (hc.comp (continuous_const.sub continuous_id).continuousOn (fun _ hx => refl hx)).div
      (hc.mono (Icc_subset_Icc az le_rfl)) (fun x hx => (hpos x hx).ne')
  have D (x : ℝ) (hx : x ∈ Ioo z b) : HasDerivAt Y (-(2*α*Y x + p*(1+(Y x)^2))) x := by
    have hx' : x ∈ Ioo a b := ⟨az.trans_lt hx.1, hx.2⟩
    have ht : a+b-x ∈ Ioo a b := by constructor <;> linarith [hx'.1,hx'.2]
    have hden := (hpos x (Ioo_subset_Icc_self hx)).ne'
    have dx := ode x hx'
    have dt := ode _ ht
    rw [show a+b-(a+b-x) = x by ring] at dt
    apply ((dt.comp x ((hasDerivAt_id x).const_sub (a+b))).div dx hden).congr_deriv
    dsimp [Y, Function.comp_def, id]
    field_simp
    ring
  have final (x : ℝ) (hx : x ∈ Ioo z b) : HasDerivAt (fun t => travel α p (Y t)) 1 x := by
    have hy := mem (Ioo_subset_Icc_self hx)
    apply ((travel_hasStrictDerivAt ha hp hy).hasDerivAt.comp x (D x hx)).congr_deriv
    dsimp only [density]
    rw [neg_mul_neg, inv_mul_cancel₀ (denom_pos ha.le hp hy.1).ne']
  have cont : ContinuousOn (fun t => travel α p (Y t)) (Icc z b) :=
    (show ContinuousOn (travel α p) (Icc 0 1) from fun _ hy =>
      (travel_hasStrictDerivAt ha hp hy).hasDerivAt.continuousAt.continuousWithinAt).comp yc (fun _ hx => mem hx)
  have integ := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zb cont final intervalIntegrable_const
  have hzpos := hpos z ⟨le_rfl,zb⟩
  have hz : Y z = 1 := by
    change f (a+b-z) / f z = 1
    rw [show a+b-z = z by dsimp [z]; ring, div_self hzpos.ne']
  have hstart : travel α p 1 = 0 := by simp [travel]
  have hstop : Y b = f a / f b := by simp [Y]
  simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one, hstop, hz, hstart, sub_zero] at integ
  dsimp [z] at integ
  linarith

end JFIC
