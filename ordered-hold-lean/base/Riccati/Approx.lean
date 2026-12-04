import Riccati.Model

open Set MeasureTheory JFIWeighted
noncomputable section
namespace JFIC

private def iter (K : (ℝ → ℝ) → ℝ → ℝ) (b : ℝ) : ℕ → ℝ → ℝ
  | 0 => fun _ => 1
  | n+1 => fun x => b⁻¹ * K (iter K b n) x

private def partialSum (f : ℕ → ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => f 0
  | n+1 => fun x => partialSum f n x + f (n+1) x

private theorem scale_good {h c : ℝ} {f : ℝ → ℝ} (hc : 0 ≤ c) (hf : Good h f) :
    Good h (fun x => c * f x) :=
  ⟨continuousOn_const.mul hf.cont, fun _ hx _ hy hxy =>
    mul_le_mul_of_nonneg_left (hf.mono hx hy hxy) hc, fun x hx => mul_nonneg hc (hf.nn x hx)⟩

private theorem add_good {h : ℝ} {f g : ℝ → ℝ} (hf : Good h f) (hg : Good h g) :
    Good h (fun x => f x + g x) :=
  ⟨hf.cont.add hg.cont, fun _ hx _ hy hxy => add_le_add (hf.mono hx hy hxy) (hg.mono hx hy hxy),
    fun x hx => add_nonneg (hf.nn x hx) (hg.nn x hx)⟩

private theorem scale_norm (h : ℝ) {c : ℝ} (hc : 0 ≤ c) (f : ℝ → ℝ) :
    cellNorm h (fun x => c * f x) = c * cellNorm h f := by
  simp only [cellNorm, mul_pow, intervalIntegral.integral_const_mul,
    Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]

/-- At the actual gain, critical Neumann polynomials normalized by their endpoint
height have uniformly vanishing cell defect. -/
theorem approx_exists {h d α : ℝ} (hh : 0 < h) (hd : 0 ≤ d) (ha : 0 ≤ α)
    (hb : 0 < gain hh hd ha) (n : ℕ) : Approx h d α (gain hh hd ha) n := by
  let b := gain hh hd ha
  let K := cell h d α
  let f := iter K b
  let F := partialSum f
  change 0 < b at hb
  have hf (j : ℕ) : Good h (f j) := by
    induction j with
    | zero => exact ⟨continuousOn_const, fun _ _ _ _ _ => le_rfl, fun _ _ => zero_le_one⟩
    | succ j ih => exact scale_good (inv_nonneg.mpr hb.le) (cell_good hh hd ha ih)
  have hF (j : ℕ) : Good h (F j) := by
    induction j with
    | zero => exact hf 0
    | succ j ih => exact add_good ih (hf (j+1))
  have hlow (j : ℕ) (x : ℝ) (hx : x ∈ Icc 0 h) : 1 ≤ F j x := by
    induction j with
    | zero => exact le_rfl
    | succ j ih => exact le_add_of_le_of_nonneg ih ((hf (j+1)).nn x hx)
  have step (j : ℕ) (x : ℝ) : K (f j) x = b * f (j+1) x := by
    change _ = b * (b⁻¹ * _)
    rw [← mul_assoc, mul_inv_cancel₀ hb.ne', one_mul]
  have tel (j : ℕ) (x : ℝ) : K (F j) x = b * (F j x - 1 + f (j+1) x) := by
    induction j with
    | zero => simpa [F, partialSum, f, iter] using step 0 x
    | succ j ih =>
      change cell h d α (fun t => F j t + f (j+1) t) x = b * (F j x + f (j+1) x - 1 + _)
      rw [cell_add hh (hF j).cont (hf (j+1)).cont]
      change K (F j) x + K (f (j+1)) x = _
      rw [ih, step]; ring
  have atH : h ∈ Icc 0 h := ⟨hh.le, le_rfl⟩
  -- A tail with endpoint below 1 would make the polynomial a strict supersolution.
  have tailLarge (j : ℕ) : 1 ≤ f (j+1) h := by
    by_contra! hbad
    let e := (1 - f (j+1) h) / F j h
    have hheight := hlow j h atH
    have hpos : 0 < F j h := zero_lt_one.trans_le hheight
    have he : 0 < e := div_pos (sub_pos.mpr hbad) hpos
    have heq : e * F j h = 1 - f (j+1) h := div_mul_cancel₀ _ hpos.ne'
    have he1 : e ≤ 1 := by
      apply (div_le_iff₀ hpos).mpr
      linarith [(hf (j+1)).nn h atH]
    let c := b * (1 - e)
    have hc : 0 ≤ c := mul_nonneg hb.le (sub_nonneg.mpr he1)
    have hcb : c < b := by dsimp [c]; nlinarith only [mul_pos hb he]
    have sup (x : ℝ) (hx : x ∈ Icc 0 h) : cell h d α (F j) x ≤ c * F j x := by
      change K (F j) x ≤ _
      rw [tel]
      dsimp only [c]
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ hb.le
      have hmul := mul_le_mul_of_nonneg_left ((hF j).mono hx atH hx.2) he.le
      linarith only [hmul, heq, (hf (j+1)).mono hx atH hx.2]
    let U := JFI.uniform h d hh hd
    have hgain := schedule_gain_of_super hh hd ha hc (F j) (hF j) (hlow j) sup U
    exact hcb.not_ge ((half_norm_le_iff hh hd ha U hc).mpr hgain)
  have height (j : ℕ) : (j : ℝ) + 1 ≤ F j h := by
    induction j with
    | zero => exact (by norm_num : (0 : ℕ) + (1 : ℝ) ≤ 1)
    | succ j ih =>
      change ((j+1 : ℕ) : ℝ) + 1 ≤ F j h + f (j+1) h
      push_cast; linarith only [ih, tailLarge j]
  have bound := uniform_cell_bound hh hd ha (half_gain_norm hh hd ha (JFI.uniform h d hh hd))
  have normBound (j : ℕ) : cellNorm h (f j) ≤ cellNorm h (f 0) := by
    induction j with
    | zero => exact le_rfl
    | succ j ih =>
      change cellNorm h (fun x => b⁻¹ * K (f j) x) ≤ _
      rw [scale_norm h (inv_nonneg.mpr hb.le)]
      calc b⁻¹ * cellNorm h (K (f j)) ≤ b⁻¹ * (b * cellNorm h (f j)) :=
            mul_le_mul_of_nonneg_left (bound _ (hf j)) (inv_nonneg.mpr hb.le)
        _ = cellNorm h (f j) := by rw [← mul_assoc, inv_mul_cancel₀ hb.ne', one_mul]
        _ ≤ _ := ih
  obtain ⟨C,hC,smooth⟩ := smoothing hh hd ha
  let D := C * cellNorm h (f 0)
  have hD : 0 ≤ D := mul_nonneg hC (Real.sqrt_nonneg _)
  have tailBound (j : ℕ) (x : ℝ) (hx : x ∈ Icc 0 h) : b * f (j+1) x ≤ D := by
    rw [← step]
    exact (smooth _ (hf j) x hx).trans (mul_le_mul_of_nonneg_left (normBound j) hC)
  obtain ⟨j, hj⟩ := exists_nat_gt ((b+D)*((n : ℝ)+1))
  have Hpos := zero_lt_one.trans_le (hlow j h atH)
  refine ⟨fun x => (F j h)⁻¹ * F j x, scale_good (inv_nonneg.mpr Hpos.le) (hF j),
    inv_mul_cancel₀ Hpos.ne', ?_⟩
  intro x hx
  rw [cell_smul]
  change |(F j h)⁻¹ * K (F j) x - b * ((F j h)⁻¹ * F j x)| ≤ _
  rw [tel, show (F j h)⁻¹ * (b * (F j x - 1 + f (j+1) x)) - b * ((F j h)⁻¹ * F j x) =
        (b * f (j+1) x - b) / F j h by ring, abs_div, abs_of_pos Hpos]
  have err : |b * f (j+1) x - b| ≤ b + D := by
    apply abs_le.mpr
    constructor <;> linarith only [mul_nonneg hb.le ((hf (j+1)).nn x hx), tailBound j x hx, hb, hD]
  have hn : 0 < (n : ℝ) + 1 := by positivity
  apply (div_le_div_iff₀ Hpos hn).mpr
  linarith only [mul_le_mul_of_nonneg_right err hn.le, hj, height j]

end JFIC
