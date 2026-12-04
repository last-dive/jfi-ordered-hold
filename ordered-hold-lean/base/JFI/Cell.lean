import JFI.Model
import JFI.CellGlue
import JFI.Piece
import JFI.Trig

open Set MeasureTheory Filter
noncomputable section
namespace JFI

/-- The two reflected trigonometric arcs, normalized to meet at value `1`,
solve the cell integral equation for any root in the physical range. -/
theorem cellData_of_residual {m : ℕ} {h b z : ℝ} (hh : 0 < h) (hb : 0 ≤ b) (hbh : b < h)
    (hz : 0 < z) (hzπ : z ≤ Real.pi / 4) (hr : residual m (b/h) z = 0) :
    Nonempty (CellData h b (h/(2*z)) m) := by
  let c := h-b
  let β := b/h
  let g := h/(2*z)
  have hg : 0 < g := div_pos hh (by positivity)
  have hc : 0 < c := sub_pos.mpr hbh
  have hβ : 0 ≤ β := div_nonneg hb hh.le
  have hβ1 : β < 1 := (div_lt_one hh).mpr hbh
  have angle (l : ℝ) : l/2/g = l/h*z := by
    dsimp [g]
    field_simp
  have cc : c/h = 1-β := by dsimp [c,β]; rw [sub_div, div_self hh.ne']
  have hca : c/(2*g) ≤ Real.pi/4 := by
    rw [div_mul_eq_div_div, angle,cc]; nlinarith [mul_nonneg hβ hz.le]
  have hba : b/(2*g) ≤ Real.pi/4 := by
    rw [div_mul_eq_div_div, angle]
    exact (mul_le_of_le_one_left hz.le hβ1.le).trans hzπ
  have ep (l : ℝ) : piece l g l = Real.cos (l/h*z) + Real.sin (l/h*z) := by
    simp only [piece,wave,show l-l/2 = l/2 by ring,angle]
  have zp (l : ℝ) : piece l g 0 = Real.cos (l/h*z) - Real.sin (l/h*z) := by
    rw [piece,wave,zero_sub,neg_div,angle,Real.cos_neg,Real.sin_neg,sub_eq_add_neg]
  obtain ⟨hl,hr',eq⟩ := endpoint_match hz hzπ hβ hβ1 hr
  have hlp : 0 < piece c g c := by rwa [ep,cc]
  have hrp : 0 < piece b g 0 := by rwa [zp]
  have mat : ((m:ℝ)+1)*(piece b g b / piece b g 0 - piece c g 0 / piece c g c) = 1 := by
    simpa only [ep,zp,cc] using eq
  let L := fun t => piece c g t / piece c g c
  let R := fun t => piece b g t / piece b g 0
  apply cellData_glue hb hbh L R
  · exact (continuous_piece c g).div_const _
  · exact (continuous_piece b g).div_const _
  · intro x hx y hy hxy
    exact div_le_div_of_nonneg_right (piece_mono hg hca hx hy hxy) hlp.le
  · intro x hx y hy hxy
    exact div_le_div_of_nonneg_right (piece_mono hg hba hx hy hxy) hrp.le
  · exact div_nonneg (piece_nonneg hg hca ⟨le_rfl,hc.le⟩) hlp.le
  · intro x hx; exact div_pos (piece_pos hg hca hx) hlp
  · exact div_self hlp.ne'
  · exact div_self hrp.ne'
  · intro x _
    change (∫ t in c-x..c, piece c g t / piece c g c) = g*(L x-L 0)
    rw [intervalIntegral.integral_div, integral_piece_tail hg]
    dsimp [L]; ring
  · intro x _
    change (∫ t in b-x..b, piece b g t / piece b g 0) = g*(R x-R 0)
    rw [intervalIntegral.integral_div, integral_piece_tail hg]
    dsimp [R]; ring
  · exact mat

end JFI
