import JFI.PhaseOne
import Phase2.Main
import Riccati.Main

open Set MeasureTheory JFIWeighted JFIC
noncomputable section
namespace PaperInterfaces

-- §§2–3: the paper's positive integral is the negative of the physical error.
def paperWindow {h d α : ℝ} (hh : 0 < h) (hd : 0 ≤ d) (ha : 0 ≤ α) (S : JFI.Schedule h d) :
    JFI.HalfL2 →L[ℝ] JFI.HalfL2 := -(weightedHalfLink hh hd ha S)

theorem action {h d α : ℝ} (hh : 0 < h) (hd : 0 ≤ d) (ha : 0 ≤ α) (S : JFI.Schedule h d) (f : JFI.HalfL2) :
    ∀ᵐ t ∂volume.restrict (Ici (0:ℝ)), (t < S.a 0 → paperWindow hh hd ha S f t = 0) ∧
      ∀ k, S.a k ≤ t → t < S.a (k+1) → paperWindow hh hd ha S f t =
        ∫ v in S.s k..t, Real.exp (α*(t-v))*f v := by
  filter_upwards [(phaseA hh hd ha S).1 f, Lp.coeFn_neg (weightedHalfLink hh hd ha S f)] with t ht hn
  have hneg : paperWindow hh hd ha S f t = -(weightedHalfLink hh hd ha S f t) := hn
  exact ⟨fun pre => by rw [hneg, ht.1 pre, neg_zero], fun k a b => by rw [hneg, ht.2 k ⟨a,b⟩, neg_neg]⟩

-- §4: zero exponent recovers the stage-19 sharp-root value for every delay ratio.
theorem zero_family {h d l δ H : ℝ} (hl : 0 < l) (hlh : l ≤ h) (hδ : 0 ≤ δ)
    (hδd : δ ≤ d) (hH : h+d ≤ H) :
    let hh := hl.trans_le hlh; let hd := hδ.trans hδd
    IsGreatest ((fun S => ‖paperWindow hh hd (le_refl (0:ℝ)) S‖) ''
      {S : JFI.Schedule h d | JFI.Original l δ H S}) (h/(2*JFI.sharpRoot h d hh hd)) := by
  dsimp only
  let hh := hl.trans_le hlh; let hd := hδ.trans hδd
  have mx := (phaseB hl hlh hδ hδd hH (le_refl (0:ℝ))).2.2
  have e : ‖weightedHalfLink hh hd (le_refl (0:ℝ)) (JFI.uniform h d hh hd)‖ =
      h/(2*JFI.sharpRoot h d hh hd) := by
    rw [half_zero, JFI.norm_halfLink, JFI.uniform_norm_eq hh hd (JFI.sharpRoot_spec hh hd)]
  rw [e] at mx
  simpa only [paperWindow, norm_neg] using mx

-- §4.1: a standalone candidate condition with the manuscript's integral, two lengths, and signs.
def paperRoot (h d α q : ℝ) : Prop :=
  let m := ⌊d/h⌋₊; let r := d - (m:ℝ)*h; let c := h-r
  let T := ∫ w in Ioi (1:ℝ), (2*α*w+q*(1+w^2))⁻¹
  0 < q ∧ if d = 0 then T = h/2 else
    max r c/2 < T ∧ ratio α q r - (ratio α q c)⁻¹ =
      Real.exp (α*d) / ∑ j ∈ Finset.range (m+1), Real.exp (α*((j:ℝ)*h))

-- Linear maps and set of legal histories remain the same, not just the candidate equation.
theorem unique_root_and_family {h d l δ H α : ℝ} (hl : 0 < l) (hlh : l ≤ h) (hδ : 0 ≤ δ)
    (hδd : δ ≤ d) (hH : h+d ≤ H) (ha : 0 < α) :
    let hh := hl.trans_le hlh; let hd := hδ.trans hδd; let U := JFI.uniform h d hh hd
    let A := {S : JFI.Schedule h d | JFI.Original l δ H S}
    (∃! q, paperRoot h d α q) ∧ U ∈ A ∧ ∀ q, paperRoot h d α q →
      ‖paperWindow hh hd ha.le U‖ = q⁻¹ ∧ IsGreatest ((fun S => ‖paperWindow hh hd ha.le S‖) '' A) q⁻¹ := by
  dsimp only
  let hh := hl.trans_le hlh; let hd := hδ.trans hδd
  obtain ⟨_, hp, uniq⟩ := phaseC hh hd ha
  refine ⟨⟨_, hp, fun q hq => uniq q hq⟩, JFI.uniform_original hh hd hlh hδd hH, ?_⟩
  intro q hq
  have maxv := family_value hl hlh hδ hδd hH ha (show Root h d α q from hq)
  have old := (phaseB hl hlh hδ hδd hH ha.le).2.2
  simpa only [paperWindow, norm_neg] using And.intro (old.unique maxv) maxv

-- R has physical time argument L/2. Any IVP solution on a compact pre-pole prefix gives this R.
theorem ratio_from_ivp {α q L : ℝ} (ha : 0 < α) (hq : 0 < q) (hL : 0 ≤ L)
    (ht : L/2 < pole α q) (f : ℝ → ℝ) (hc : ContinuousOn f (Icc 0 (L/2))) (hi : f 0 = 1)
    (hd : ∀ t ∈ Ico 0 (L/2), HasDerivWithinAt f (2*α*f t + q*(1+(f t)^2)) (Ici t) t) :
    f (L/2) = ratio α q L :=
  first_pole_unique ha hq ht hc hi hd ⟨div_nonneg hL (by norm_num),le_rfl⟩

-- All scales at the zero-delay transition, not just the unit case in Acceptance22.
theorem transition_all_scales {h α : ℝ} (hh : 0 < h) (ha : 0 < α) (transition : α*h=1) :
    gain hh (d := 0) le_rfl ha.le = h ∧ pole α α = h/2 ∧ ¬h/2 < pole α α := by
  have t : pole α α = h/2 := by
    rw [pole_diag ha]; apply (div_eq_div_iff (by positivity : (2:ℝ)*α ≠ 0) (by norm_num : (2:ℝ) ≠ 0)).2
    nlinarith only [transition]
  have p : Root h 0 α α := ⟨ha, by simpa using t⟩
  have e := (phaseC hh (d := 0) le_rfl ha).2.2 α p
  change α = (gain hh (d := 0) le_rfl ha.le)⁻¹ at e
  have ih : α⁻¹ = h := by field_simp [ha.ne']; nlinarith only [transition]
  exact ⟨by simpa only [inv_inv,ih] using congrArg Inv.inv e.symm, t, by rw [t]; exact lt_irrefl _⟩

-- Cross a period with the long remainder (the delivered 5/4 example has the short remainder).
theorem opposite_lengths :
    let q := (gain (h := 2) (d := 7/2) (α := 1/2) (by norm_num) (by norm_num) (by norm_num))⁻¹
    3/4 < pole (1/2) q ∧ ratio (1/2) q (3/2) - (ratio (1/2) q (1/2))⁻¹ = Real.exp (7/4)/(1+Real.exp 1) := by
  have e := (phaseC (h := 2) (d := 7/2) (α := 1/2) (by norm_num) (by norm_num) (by norm_num)).2.1.2
  norm_num [remLen,cut,JFI.turns,E,Q,Finset.sum_range_succ,gain] at e ⊢
  exact e

-- §§5–6.3: stage 20 uses the exact UNWEIGHTED radii; no claim on any weighted grid/decimal solver.
private theorem zero_radius (h : ℝ) (hh : 0 < h) :
    ‖paperWindow hh (d := JFI180.d) (by norm_num) (le_refl (0:ℝ)) (JFI.uniform h JFI180.d hh (by norm_num))‖
      = JFI180.exactGain h hh := by
  rw [paperWindow,norm_neg,half_zero,JFI.norm_halfLink,JFI.uniform_norm_eq hh (by norm_num) (JFI.sharpRoot_spec hh (by norm_num))]; rfl

theorem fixed180 :
    let G := fun h (hh : 0 < h) => ‖paperWindow hh (d := JFI180.d) (by norm_num) (le_refl (0:ℝ)) (JFI.uniform h JFI180.d hh (by norm_num))‖
    JFI180.MatrixCert (G JFI180.h1 (by norm_num)) (G JFI180.h2 (by norm_num)) ∧
       ¬JFI180.MatrixCert (JFI180.split JFI180.h1 JFI180.d) (JFI180.split JFI180.h2 JFI180.d) := by
  dsimp only
  rw [zero_radius,zero_radius]
  exact JFI180.separation180.2

#print axioms action
#print axioms zero_family
#print axioms unique_root_and_family
#print axioms ratio_from_ivp
#print axioms transition_all_scales
#print axioms opposite_lengths
#print axioms fixed180
end PaperInterfaces
