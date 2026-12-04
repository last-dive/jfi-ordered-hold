import JFI.Model

open Set MeasureTheory Filter
noncomputable section
namespace JFI

/-- Glue two normalized shapes whose reflected tails are given by their increments.
Only the values at the splice are matched, not the derivatives. -/
theorem cellData_glue {m : ℕ} {h b g : ℝ} (hb : 0 ≤ b) (hbh : b < h)
    (L R : ℝ → ℝ) (hL : Continuous L) (hR : Continuous R)
    (mL : MonotoneOn L (Icc 0 (h-b))) (mR : MonotoneOn R (Icc 0 b))
    (h0 : 0 ≤ L 0) (pL : ∀ x ∈ Ioc 0 (h-b), 0 < L x)
    (eL : L (h-b) = 1) (eR : R 0 = 1)
    (iL : ∀ x ∈ Icc 0 (h-b), (∫ t in h-b-x..h-b, L t) = g*(L x-L 0))
    (iR : ∀ x ∈ Icc 0 b, (∫ t in b-x..b, R t) = g*(R x-R 0))
    (matchEq : ((m:ℝ)+1)*(R b-L 0) = 1) : Nonempty (CellData h b g m) := by
  let c := h-b
  have hc : 0 ≤ c := sub_nonneg.mpr hbh.le
  have hcb : c+b = h := sub_add_cancel ..
  let F := fun t => if t ≤ c then L t else R (t-c)
  have fl {x} (hx : x ≤ c) : F x = L x := if_pos hx
  have fr {x} (hx : c ≤ x) : F x = R (x-c) := by
    rcases hx.eq_or_lt with rfl|hx
    · simp [F, c, eL, eR]
    · exact if_neg hx.not_ge
  have cf : Continuous F := by
    apply hL.if_le (hR.comp (continuous_id.sub continuous_const)) continuous_id continuous_const
    intro x hx
    change x = c at hx
    subst x
    simpa [c, eR] using eL
  have fm : MonotoneOn F (Icc 0 h) := by
    intro x hx y hy hxy
    by_cases hxc : x ≤ c
    · rw [fl hxc]
      by_cases hyc : y ≤ c
      · exact (mL ⟨hx.1,hxc⟩ ⟨hy.1,hyc⟩ hxy).trans_eq (fl hyc).symm
      · rw [fr (le_of_not_ge hyc)]
        calc L x ≤ L c := mL ⟨hx.1,hxc⟩ ⟨hc,le_rfl⟩ hxc
             _ = R 0 := eL.trans eR.symm
             _ ≤ R (y-c) := mR ⟨le_rfl,hb⟩ ⟨by linarith,by linarith [hy.2]⟩ (by linarith)
    · have cx := le_of_not_ge hxc
      rw [fr cx, fr (cx.trans hxy)]
      exact mR ⟨by linarith,by linarith [hx.2]⟩ ⟨by linarith,by linarith [hy.2]⟩ (by linarith)
  have tailL (x : ℝ) (hx : x ∈ Icc 0 c) :
      (∫ t in c-x..c, F t) = g*(L x-L 0) := by
    refine Eq.trans (intervalIntegral.integral_congr (g := L) ?_) (iL x hx)
    intro t ht
    rw [uIcc_of_le (sub_le_self c hx.1)] at ht
    exact fl ht.2
  have tailR (y : ℝ) (hy : y ∈ Icc 0 b) :
      (∫ t in h-y..h, F t) = g*(R y-R 0) := by
    calc _ = ∫ t in h-y..h, R (t-c) := by
               apply intervalIntegral.integral_congr
               intro t ht
               rw [uIcc_of_le (sub_le_self h hy.1)] at ht
               exact fr (by linarith [ht.1,hy.2])
         _ = ∫ t in b-y..b, R t := by
               rw [intervalIntegral.integral_comp_sub_right]
               congr 1 <;> linarith
         _ = _ := iR y hy
  have rightMass : (∫ t in c..h, F t) = g*(R b-1) := by simpa [c,eR] using tailR b ⟨hb,le_rfl⟩
  have split (a : ℝ) : (∫ t in a..h, F t) = (∫ t in a..c, F t) + (∫ t in c..h, F t) :=
    (intervalIntegral.integral_add_adjacent_intervals (cf.intervalIntegrable ..) (cf.intervalIntegrable ..)).symm
  have mass : (∫ t in 0..h, F t) = g*(R b-L 0) := by
    have leftMass := tailL c ⟨hc,le_rfl⟩
    rw [sub_self] at leftMass
    rw [split 0, leftMass, rightMass, show L c = 1 from eL]
    ring
  refine ⟨⟨F,cf.continuousOn,fm,?_,?_,?_,?_⟩⟩
  · intro x hx
    have h0F : 0 ≤ F 0 := (fl hc).symm ▸ h0
    exact h0F.trans (fm ⟨le_rfl,by linarith⟩ hx hx.1)
  · intro x hx
    by_cases hxc : x ≤ c
    · rw [fl hxc]; exact pL x ⟨hx.1,hxc⟩
    · have hm := fm (a := c) (b := x) ⟨hc,by linarith⟩ ⟨hx.1.le,hx.2⟩ (le_of_not_ge hxc)
      rw [fl le_rfl, show L c = 1 from eL] at hm
      linarith
  · intro x hx
    change g*F x = (m:ℝ)*(∫ t in 0..h, F t) + ∫ t in c-x..h, F t
    rw [fl hx.2, mass, split _, tailL x hx, rightMass]
    linear_combination -g * matchEq
  · intro x hx
    have hy : x-c ∈ Icc 0 b := ⟨sub_nonneg.mpr hx.1, by linarith [hx.2]⟩
    rw [fr hx.1, mass, show 2*h-b-x = h-(x-c) by dsimp [c]; ring, tailR (x-c) hy,eR]
    linear_combination -g * matchEq

end JFI
