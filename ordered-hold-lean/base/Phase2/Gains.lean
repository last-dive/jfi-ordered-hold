import Phase2.Model

open Set
noncomputable section
namespace JFI180

-- Two rational polynomials enclosing sine on [0,1].
private def hi (x : ℝ) := x - x^3/6 + x^5/100
private def lo (x : ℝ) := x - x^3/6 - x^5/100

private lemma sin_enclosure {x : ℝ} (h0 : 0 ≤ x) (h1' : x ≤ 1) :
    lo x ≤ Real.sin x ∧ Real.sin x ≤ hi x := by
  have h := Real.sin_bound (x := x) (by rwa [abs_of_nonneg h0])
  rw [abs_of_nonneg h0, abs_le] at h
  constructor <;> simp only [lo, hi] <;> linarith [h.1, h.2]

/-- The double-angle identity transfers the accurate sine enclosure at half the
argument to a lower enclosure for cosine, without any approximate constants. -/
private lemma residual_neg {x b : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1)
    (hy : 0 ≤ (1-2*b)*x) (hy' : (1-2*b)*x ≤ 1)
    (cert : 2*hi x - (1-2*(hi (x/2))^2) - lo ((1-2*b)*x) < 0) :
    JFI.residual 0 b x < 0 := by
  have hh := (sin_enclosure (x := x/2) (by linarith) (by linarith)).2
  have hp : 0 ≤ Real.sin (x/2) := Real.sin_nonneg_of_nonneg_of_le_pi
    (by linarith) (by linarith [Real.pi_gt_three])
  have hs := pow_le_pow_left₀ hp hh 2
  have hc := Real.cos_two_mul_eq_one_sub (x/2)
  rw [show 2*(x/2) = x by ring] at hc
  simp only [JFI.residual, Nat.cast_zero, zero_add, mul_one]
  linarith [(sin_enclosure hx hx').2, (sin_enclosure hy hy').1]

private lemma gain_of_negative {h C : ℝ} (S : JFI.Schedule h d) (hh : 0 < h) (hC : 0 < C)
    (hπ : h/(2*C) ≤ Real.pi/4)
    (hr : JFI.residual (JFI.turns h d) (JFI.fraction h d) (h/(2*C)) < 0) :
    JFI.IsGain S C := by
  have hd : 0 ≤ d := by norm_num [d]
  obtain ⟨z,hz,_⟩ := JFI.unique_sharp_root hh hd
  obtain ⟨hb,hb',_⟩ := JFI.delay_floor_split hh hd
  have hm := JFI.residual_strictMonoOn (m := JFI.turns h d) hb hb'
  have hz' : h/(2*C) ≤ z := by
    by_contra! hn
    have hl := hm.monotoneOn ⟨hz.1.1.le,hz.1.2⟩ ⟨by positivity,hπ⟩ hn.le
    exact (not_le_of_gt hr) (hz.2 ▸ hl)
  have hmul := (div_le_iff₀ (by positivity : 0 < 2*C)).mp hz'
  have hbound : h/(2*z) ≤ C := (div_le_iff₀ (mul_pos (by norm_num) hz.1.1)).mpr (by linarith)
  have hg := (JFI.two_sided hh hd hz).1 S
  refine ⟨hC.le, fun f hf => (hg.2 f hf).trans ?_⟩
  gcongr

/-- Uniform unweighted channel-one gain, including nonperiodic schedules. -/
theorem gain_one (S : JFI.Schedule h1 d) : JFI.IsGain S (439/1000) := by
  apply gain_of_negative S (by norm_num [h1]) (by norm_num)
  · norm_num [h1]; linarith [Real.pi_gt_three]
  · have ht : JFI.turns h1 d = 0 := by norm_num [JFI.turns, h1, d]
    rw [JFI.fraction, ht]
    apply residual_neg <;> norm_num [h1,d,lo,hi]

/-- Uniform unweighted channel-two gain, including nonperiodic schedules. -/
theorem gain_two (S : JFI.Schedule h2 d) : JFI.IsGain S (1799/10000) := by
  apply gain_of_negative S (by norm_num [h2]) (by norm_num)
  · norm_num [h2]; linarith [Real.pi_gt_three]
  · have ht : JFI.turns h2 d = 0 := by norm_num [JFI.turns, h2, d]
    rw [JFI.fraction, ht]
    apply residual_neg <;> norm_num [h2,d,lo,hi]

/-- Exponential inflation at the largest channel-one window length. -/
theorem inflate_one : Real.exp (rate*(h1+d))*(439/1000) ≤ g1 := by
  have he := Real.exp_bound_div_one_sub_of_interval (x := rate*(h1+d))
    (by norm_num [rate,h1,d]) (by norm_num [rate,h1,d])
  norm_num [rate,h1,d,g1] at he ⊢
  linarith

/-- Exponential inflation at the largest channel-two window length. -/
theorem inflate_two : Real.exp (rate*(h2+d))*(1799/10000) ≤ g2 := by
  have he := Real.exp_bound_div_one_sub_of_interval (x := rate*(h2+d))
    (by norm_num [rate,h2,d]) (by norm_num [rate,h2,d])
  norm_num [rate,h2,d,g2] at he ⊢
  linarith

end JFI180
