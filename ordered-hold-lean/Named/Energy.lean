import Named.Storage

open Set MeasureTheory Matrix
noncomputable section
namespace JFID.CL

variable {m : ℕ} {n : Fin m → ℕ}

theorem block_energy_int (R : Weights n) (v : ℝ → Vec n) {T : ℝ} (hT : 0 ≤ T)
    (hv : ∀ j, MemLp (fun t => v t j) 2 (volume.restrict (Icc 0 T))) :
    IntervalIntegrable (fun t => bquad R (v t)) volume 0 T := by
  apply (intervalIntegrable_iff_integrableOn_Icc_of_le hT).2
  apply integrable_finsetSum; intro i _
  exact storage_bilin_integrable (R i) (fun j => hv ⟨i,j⟩) (fun j => hv ⟨i,j⟩)

theorem scaled_block_int (R : Weights n) (γ : Fin m → ℝ) (v : ℝ → Vec n) {T : ℝ} (hT : 0 ≤ T)
    (hv : ∀ j, MemLp (fun t => v t j) 2 (volume.restrict (Icc 0 T))) :
    IntervalIntegrable (fun t => gquad R γ (v t)) volume 0 T := by
  apply (intervalIntegrable_iff_integrableOn_Icc_of_le hT).2
  apply integrable_finsetSum; intro i _
  exact (storage_bilin_integrable (R i) (fun j => hv ⟨i,j⟩) (fun j => hv ⟨i,j⟩)).const_mul _

/-- An integrated supply inequality, used only after deriving the hard block
bounds from finite, physically truncated inputs. -/
theorem supply_integrate {T : ℝ} (hT : 0≤T) {D U V : ℝ → ℝ} {b : ℝ}
    (hD : IntervalIntegrable D volume 0 T) (hU : IntervalIntegrable U volume 0 T)
    (hV : IntervalIntegrable V volume 0 T)
    (hdiss : ∀ t ∈ Icc 0 T, D t + U t - V t ≤ 0)
    (hhard : (∫ t in 0..T, V t) ≤ (∫ t in 0..T, U t) + b) : (∫ t in 0..T, D t) ≤ b := by
  have e := intervalIntegral.integral_mono_on hT hD (hV.sub hU) (fun t ht =>
    show D t ≤ V t - U t by linarith only [hdiss t ht])
  change _ ≤ ∫ t in 0..T, V t-U t at e
  rw [intervalIntegral.integral_sub hV hU] at e
  linarith

theorem euc_nonneg (x : Vec n) : 0 ≤ euc x := Real.sqrt_nonneg _

theorem euc_pos_smul {a : ℝ} (ha : 0 ≤ a) (x : Vec n) : euc (a • x) = a * euc x := by
  simp only [euc, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum,
    Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha]

/-- Qualitative coercivity suffices; the resulting constant is independent of
both the packet sequences and the length of observation. -/
theorem bound_of_storage {P : Mat n} {α a b c : ℝ} (ha : 0<a) (hb : 0≤b) (hc : 0≤c)
    (hP : ∀ v : Vec n, a*(euc v)^2 ≤ quad P v ∧ quad P v ≤ b*(euc v)^2)
    {t : ℝ} {x : ℝ → Vec n} {x0 u : Vec n} (hstor : quad P (Xw α x t) - quad P x0 ≤
      c*(max (euc x0) (euc u))^2) :
    euc (x t) ≤ (1 + Real.sqrt ((b+c)/a)) * Real.exp (-α*t) * max (euc x0) (euc u) := by
  let J := max (euc x0) (euc u)
  have jpos : 0 ≤ J := (euc_nonneg _).trans (le_max_left _ _)
  have e0 : b * euc x0 ^ 2 ≤ b * J^2 := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (euc_nonneg _) (le_max_left ..) 2) hb
  have eq : (euc (Xw α x t))^2 ≤ (b+c)/a * J^2 := by
    rw [div_mul_eq_mul_div, le_div_iff₀ ha]
    change _ ≤ c*J^2 at hstor
    nlinarith only [(hP (Xw α x t)).1, (hP x0).2, hstor, e0]
  have hbc : 0 ≤ (b+c)/a := div_nonneg (add_nonneg hb hc) ha.le
  have H := Real.sqrt_le_sqrt eq
  rw [Real.sqrt_sq (euc_nonneg _), Real.sqrt_mul hbc, Real.sqrt_sq jpos] at H
  change euc (Real.exp (α*t) • x t) ≤ _ at H
  rw [euc_pos_smul (Real.exp_pos _).le] at H
  rw [show -α*t = -(α*t) by ring, Real.exp_neg]
  have h : euc (x t) ≤ ((1 + Real.sqrt ((b+c)/a)) * J) / Real.exp (α*t) := by
    apply (le_div_iff₀ (Real.exp_pos _)).mpr
    linarith only [H, jpos]
  convert h using 1; ring

end JFID.CL
