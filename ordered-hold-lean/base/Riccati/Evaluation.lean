import Riccati.CellData
import Riccati.Positive
import Riccati.Segment
import Riccati.Branch
import Riccati.Pole

open Set JFIWeighted
noncomputable section
namespace JFIC

/-- Starting with the integral eigen-equation (not merely its differentiated
form), recover the §4.1 equation on the correct first branch. -/
theorem profile_root {h d α b : ℝ} (hh : 0<h) (hd : 0≤d) (ha : 0<α) (hb : 0<b)
    {f : ℝ → ℝ} (hf : Good h f) (fh : f h = 1)
    (he : ∀ x ∈ Icc 0 h, cell h d α f x = b*f x) : Root h d α b⁻¹ := by
  let c := cut h d
  let r := remLen h d
  have hr : r ∈ Ico 0 h := cell_remLen_mem hh hd
  have hc : 0<c := sub_pos.mpr hr.2
  have ch : c≤h := sub_le_self _ hr.1
  have len : h-c = r := by dsimp [c,r,cut]; ring
  have cIn : c ∈ Icc 0 h := ⟨hc.le,ch⟩
  have lsub : Icc 0 c ⊆ Icc 0 h := Icc_subset_Icc le_rfl ch
  have rsub : Icc c h ⊆ Icc 0 h := Icc_subset_Icc hc.le le_rfl
  have hp := inv_pos.mpr hb
  have positive {x : ℝ} (hx : x ∈ Icc 0 h) (hL : 0<d+x) : 0<f x := by
    have pos : 0 < cell h d α f x := wprim_pos hh hL hf (by rw [fh]; norm_num)
    rw [he _ hx] at pos
    exact (mul_pos_iff_of_pos_left hb).mp pos
  obtain ⟨left, right, boundary⟩ := cell_data hh hd hb hf he
  have hl : travel α b⁻¹ (f 0 / f c) = c/2 := by
    simpa only [sub_zero] using segment_time ha hp hc.le (hf.cont.mono lsub)
      (hf.mono.mono lsub) (fun x hx => hf.nn x (lsub hx)) (fun x hx =>
        positive ⟨by linarith [hx.1], hx.2.trans ch⟩ (by linarith [hx.1])) left
  have hr' : travel α b⁻¹ (f c / f h) = r/2 := by
    rw [← len]
    exact segment_time ha hp ch (hf.cont.mono rsub) (hf.mono.mono rsub)
      (fun x hx => hf.nn x (rsub hx)) (fun x hx =>
        positive ⟨by linarith [hx.1], hx.2⟩ (by linarith [hx.1])) right
  have hh' : 0 < f h := by rw [fh]; norm_num
  have fc := positive cIn (add_pos_of_nonneg_of_pos hd hc)
  refine ⟨hp, ?_⟩
  split_ifs with hz
  · subst d
    have h0 := he 0 ⟨le_rfl,hh.le⟩
    have f0 : f 0 = 0 := by
      simpa [cell, wprim, hb.ne'] using h0.symm
    rw [pole_eq_travel ha hp]
    simpa [c, cut, remLen, JFI.turns, f0] using hl
  · have f0 := positive (x := 0) ⟨le_rfl,hh.le⟩ (by simpa using lt_of_le_of_ne hd (Ne.symm hz))
    have yl : f 0 / f c ∈ Icc 0 1 := ⟨(div_pos f0 fc).le,
      (div_le_one fc).mpr (hf.mono ⟨le_rfl,hh.le⟩ cIn hc.le)⟩
    have yr : f c / f h ∈ Icc 0 1 := ⟨(div_pos fc hh').le,
      (div_le_one hh').mpr (hf.mono cIn ⟨hh.le,le_rfl⟩ ch)⟩
    have llt := travel_strictAnti ha hp (show (0:ℝ) ∈ Icc 0 1 by simp) yl (div_pos f0 fc)
    have rlt := travel_strictAnti ha hp (show (0:ℝ) ∈ Icc 0 1 by simp) yr (div_pos fc hh')
    rw [hl] at llt
    rw [hr'] at rlt
    change max r c/2 < pole α b⁻¹ ∧ ratio α b⁻¹ r - (ratio α b⁻¹ c)⁻¹ = E h d α
    refine ⟨?_, ?_⟩
    · rw [pole_eq_travel ha hp]
      rcases le_total r c with h | h
      · simpa only [max_eq_right h] using llt
      · simpa only [max_eq_left h] using rlt
    · rw [ratio_of_travel ha hp yr hr', ratio_of_travel ha hp yl hl, inv_inv, inv_div, ← sub_div,
        boundary]
      exact mul_div_cancel_right₀ _ fc.ne'

/-- Uniqueness compares *all* positive first-branch candidates; the candidate
is not required to carry an eigenfunction or an operator-norm equality. -/
theorem root_unique {h d α p q : ℝ} (hh : 0<h) (hd : 0≤d) (ha : 0<α)
    (hp : Root h d α p) (hq : Root h d α q) : p=q := by
  obtain ⟨hp, ep⟩ := hp
  obtain ⟨hq, eq⟩ := hq
  by_cases hz : d=0
  · rw [if_pos hz, pole_eq_travel ha hp] at ep
    rw [if_pos hz, pole_eq_travel ha hq] at eq
    exact (travel_zero_strictAnti ha).injOn hp hq (ep.trans eq.symm)
  · rw [if_neg hz, pole_eq_travel ha hp] at ep
    rw [if_neg hz, pole_eq_travel ha hq] at eq
    have hr := cell_remLen_mem hh hd
    exact branch_unique ha hr.1 (sub_pos.mpr hr.2) hp hq ep.1 eq.1 ep.2 eq.2

end JFIC
