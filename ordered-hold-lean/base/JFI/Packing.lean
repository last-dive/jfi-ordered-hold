import JFI.Model
import JFI.Periodic

open Set MeasureTheory Filter
noncomputable section
namespace JFI

variable {h : ℝ} {φ : ℝ → ℝ}

/-- Membership is unique even though `Grid.cell` is given as data. -/
private lemma pack_cell (G : Grid h) {k : ℤ} {z : ℝ}
    (hl : G.node k ≤ z) (hr : z < G.node (k+1)) : G.cell z = k := by
  have hz := G.here z
  have h₁ := G.strict.lt_iff_lt.mp (lt_of_le_of_lt hl hz.2)
  have h₂ := G.strict.lt_iff_lt.mp (lt_of_le_of_lt hz.1 hr)
  omega

/-- On a subinterval of a single cell, compute the physical row integral. Endpoints
    need not carry the same actual weight as the continuous cell formula. -/
private lemma pack_iCell (G : Grid h) (hc : ContinuousOn φ (Icc 0 h)) (k : ℤ)
    {a b : ℝ} (ha : G.node k ≤ a) (hab : a ≤ b) (hb : b ≤ G.node (k+1)) :
    IntervalIntegrable (G.iWeight φ) volume a b ∧
    (∫ z in a..b, G.iWeight φ z) = ∫ t in G.node (k+1)-b..G.node (k+1)-a, φ t := by
  have he : EqOn (G.iWeight φ) (fun z => φ (G.node (k+1)-z)) (uIoo a b) := by
    rw [uIoo_of_le hab]
    intro z hz
    simp only [Grid.iWeight, Grid.right, pack_cell G (ha.trans hz.1.le) (hz.2.trans_le hb)]
  have hi : ContinuousOn (fun z => φ (G.node (k+1)-z)) (Icc a b) :=
    hc.comp (continuous_const.sub continuous_id).continuousOn fun z hz =>
      ⟨sub_nonneg.mpr (hz.2.trans hb), (sub_le_sub_left (ha.trans hz.1) _).trans (G.step k)⟩
  exact ⟨(hi.intervalIntegrable_of_Icc hab).congr_uIoo he.symm,
    (intervalIntegral.integral_congr_uIoo he).trans (intervalIntegral.integral_comp_sub_left φ _)⟩

private lemma pack_oCell (G : Grid h) (hc : ContinuousOn φ (Icc 0 h)) (k : ℤ)
    {a b : ℝ} (ha : G.node k ≤ a) (hab : a ≤ b) (hb : b ≤ G.node (k+1)) :
    IntervalIntegrable (G.oWeight φ) volume a b ∧
    (∫ z in a..b, G.oWeight φ z) = ∫ t in a-G.node k..b-G.node k, φ t := by
  have he : EqOn (G.oWeight φ) (fun z => φ (z-G.node k)) (uIoo a b) := by
    rw [uIoo_of_le hab]
    intro z hz
    simp only [Grid.oWeight, Grid.left, pack_cell G (ha.trans hz.1.le) (hz.2.trans_le hb)]
  have hi : ContinuousOn (fun z => φ (z-G.node k)) (Icc a b) :=
    hc.comp (continuous_id.sub continuous_const).continuousOn fun z hz =>
      ⟨sub_nonneg.mpr (ha.trans hz.1), (sub_le_sub_right (hz.2.trans hb) _).trans (G.step k)⟩
  exact ⟨(hi.intervalIntegrable_of_Icc hab).congr_uIoo he.symm,
    (intervalIntegral.integral_congr_uIoo he).trans (intervalIntegral.integral_comp_sub_right φ _)⟩

/-- Right-shifting the last partial cell (width `s`) to the upper edge `h` only
    increases its integral, by monotonicity of the profile on the closed cell. -/
private lemma pack_short (hc : ContinuousOn φ (Icc 0 h)) (hm : MonotoneOn φ (Icc 0 h))
    {s w : ℝ} (hs : 0 ≤ s) (hsw : s ≤ w) (hw : w ≤ h) :
    (∫ t in w-s..w, φ t) ≤ ∫ t in h-s..h, φ t := by
  have hcont (c : ℝ) (hsc : s ≤ c) (hch : c ≤ h) :
      ContinuousOn (fun t => φ (c-t)) (Icc 0 s) :=
    hc.comp (continuous_const.sub continuous_id).continuousOn fun t ht =>
      ⟨sub_nonneg.mpr (ht.2.trans hsc), (sub_le_self _ ht.1).trans hch⟩
  have bound := intervalIntegral.integral_mono_on (μ := volume) hs
    ((hcont w hsw hw).intervalIntegrable_of_Icc hs)
    ((hcont h (hsw.trans hw) le_rfl).intervalIntegrable_of_Icc hs) (fun t ht =>
      hm ⟨sub_nonneg.mpr (ht.2.trans hsw), (sub_le_self _ ht.1).trans hw⟩
        ⟨sub_nonneg.mpr ((ht.2.trans hsw).trans hw), sub_le_self _ ht.1⟩ (sub_le_sub_right hw t))
  simpa only [intervalIntegral.integral_comp_sub_left, sub_zero] using bound

section Primitive
variable (G : Grid h) (hc : ContinuousOn φ (Icc 0 h)) (hm : MonotoneOn φ (Icc 0 h))
    (M : ℝ → ℝ)
    (inc : ∀ {L w : ℝ}, 0 ≤ L → w ∈ Icc 0 h → (∫ t in 0..w, φ t) + M L ≤ M (L+w))
    (short : ∀ {s : ℝ}, s ∈ Icc 0 h → M s = ∫ t in h-s..h, φ t)

include hc hm inc short

/-- A prefix from a left node to `t`: start with the partial cell at `t`, then prepend
    all earlier full cells. No lower bound on cell widths enters the finite induction. -/
theorem packed_prefix (t : ℝ) (i : ℤ) (hi : i ≤ G.cell t) :
    IntervalIntegrable (G.iWeight φ) volume (G.node i) t ∧
    (∫ z in G.node i..t, G.iWeight φ z) ≤ M (t-G.node i) := by
  induction i, hi using Int.leInductionDown with
  | base =>
    let k := G.cell t
    have ha : G.node k ≤ t := (G.here t).1
    have hb : t ≤ G.node (k+1) := (G.here t).2.le
    obtain ⟨hi, he⟩ := pack_iCell G hc k le_rfl ha hb
    have hsw : t-G.node k ≤ G.node (k+1)-G.node k := sub_le_sub_right hb _
    have hp := pack_short hc hm (sub_nonneg.mpr ha) hsw (G.step k)
    rw [show G.node (k+1)-G.node k-(t-G.node k) = G.node (k+1)-t by ring] at hp
    exact ⟨hi, he.le.trans (hp.trans_eq (short ⟨sub_nonneg.mpr ha, hsw.trans (G.step k)⟩).symm)⟩
  | pred k hkt ih =>
    have hk : G.node (k-1) ≤ G.node k := G.strict.monotone (by omega)
    have hkt' := (G.strict.monotone hkt).trans (G.here t).1
    have hfull := pack_iCell G hc (k-1) le_rfl hk (by simp)
    have hw := G.step (k-1)
    simp only [sub_add_cancel, sub_self] at hfull hw
    obtain ⟨hf, he⟩ := hfull
    obtain ⟨hi, hb⟩ := ih
    have hp := inc (sub_nonneg.mpr hkt') ⟨sub_nonneg.mpr hk, hw⟩
    rw [show t-G.node k+(G.node k-G.node (k-1)) = t-G.node (k-1) by ring] at hp
    refine ⟨hf.trans hi, ?_⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals hf hi, he]
    exact (add_le_add_right hb _).trans hp

/-- Mirror sweep from a right node down to `t`. Work with the actual (left-closed)
    cells; the discrepancy at their right endpoints is removed by `pack_oCell`. -/
theorem packed_suffix (t : ℝ) (i : ℤ) (hi : G.cell t ≤ i) :
    IntervalIntegrable (G.oWeight φ) volume t (G.node (i+1)) ∧
    (∫ z in t..G.node (i+1), G.oWeight φ z) ≤ M (G.node (i+1)-t) := by
  induction i, hi using Int.leInduction with
  | base =>
    let k := G.cell t
    have ha : G.node k ≤ t := (G.here t).1
    have hb : t ≤ G.node (k+1) := (G.here t).2.le
    obtain ⟨hi, he⟩ := pack_oCell G hc k ha hb le_rfl
    have hsw : G.node (k+1)-t ≤ G.node (k+1)-G.node k := sub_le_sub_left ha _
    have hp := pack_short hc hm (sub_nonneg.mpr hb) hsw (G.step k)
    rw [show G.node (k+1)-G.node k-(G.node (k+1)-t) = t-G.node k by ring] at hp
    exact ⟨hi, he.le.trans (hp.trans_eq (short ⟨sub_nonneg.mpr hb, hsw.trans (G.step k)⟩).symm)⟩
  | succ k htk ih =>
    have hk : G.node (k+1) ≤ G.node (k+1+1) := G.strict.monotone (by omega)
    have htk' : t ≤ G.node (k+1) := (G.here t).2.le.trans (G.strict.monotone (by omega))
    have hfull := pack_oCell G hc (k+1) le_rfl hk le_rfl
    simp only [sub_self] at hfull
    obtain ⟨hf, he⟩ := hfull
    obtain ⟨hi, hb⟩ := ih
    have hp := inc (sub_nonneg.mpr htk') ⟨sub_nonneg.mpr hk, G.step (k+1)⟩
    rw [show G.node (k+1)-t+(G.node (k+1+1)-G.node (k+1)) = G.node (k+1+1)-t by ring] at hp
    refine ⟨hi.trans hf, ?_⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals hi hf, he, add_comm]
    exact (add_le_add_right hb _).trans hp

end Primitive

private theorem pack_cell_mono (G : Grid h) : Monotone G.cell := by
  intro x y hxy
  have H := G.strict.lt_iff_lt.mp (((G.here x).1.trans hxy).trans_lt (G.here y).2)
  omega

variable {d γ : ℝ}

private theorem pack_row_aux (G : Grid h) (P : Profile h d γ) (hh : 0 < h) (hd : 0 ≤ d) (x : ℝ) :
    IntervalIntegrable (G.iWeight P.φ) volume (G.left x) (x+d) ∧
    (∫ v in G.left x..x+d, G.iWeight P.φ v) ≤ γ*G.oWeight P.φ x := by
  obtain ⟨hi, hbound⟩ := packed_prefix G P.cont P.mono (prim h P.φ)
    (fun hL hw => tail_incr hh P.cont P.mono hL hw) (fun hs => prim_short hh hs)
    (x+d) (G.cell x) (pack_cell_mono G (le_add_of_nonneg_right hd))
  have hx : x-G.node (G.cell x) ∈ Icc 0 h := ⟨sub_nonneg.mpr (G.here x).1,
    (sub_le_sub_right (G.here x).2.le _).trans (G.step _)⟩
  rw [show x+d-G.node (G.cell x) = d+(x-G.node (G.cell x)) by ring, P.eqn _ hx] at hbound
  exact ⟨hi, hbound⟩

private theorem pack_col_aux (G : Grid h) (P : Profile h d γ) (hh : 0 < h) (hd : 0 ≤ d) (v : ℝ) :
    IntervalIntegrable (G.oWeight P.φ) volume (v-d) (G.right v) ∧
    (∫ x in v-d..G.right v, G.oWeight P.φ x) ≤ γ*G.iWeight P.φ v := by
  obtain ⟨hi, hbound⟩ := packed_suffix G P.cont P.mono (prim h P.φ)
    (fun hL hw => tail_incr hh P.cont P.mono hL hw) (fun hs => prim_short hh hs)
    (v-d) (G.cell v) (pack_cell_mono G (sub_le_self v hd))
  have hv : G.node (G.cell v+1)-v ∈ Icc 0 h := ⟨sub_nonneg.mpr (G.here v).2.le,
    (sub_le_sub_left (G.here v).1 _).trans (G.step _)⟩
  rw [show G.node (G.cell v+1)-(v-d) = d+(G.node (G.cell v+1)-v) by ring, P.eqn _ hv] at hbound
  exact ⟨hi, hbound⟩

/-- Row estimate on the actual, possibly nonuniform grid. -/
theorem packing_row (G : Grid h) (P : Profile h d γ) (hh : 0 < h) (hd : 0 ≤ d) (x : ℝ) :
    (∫ v in G.left x..x+d, G.iWeight P.φ v) ≤ γ*G.oWeight P.φ x :=
  (pack_row_aux G P hh hd x).2

/-- Transposed row estimate, with the strictly next boundary as upper endpoint. -/
theorem packing_col (G : Grid h) (P : Profile h d γ) (hh : 0 < h) (hd : 0 ≤ d) (v : ℝ) :
    (∫ x in v-d..G.right v, G.oWeight P.φ x) ≤ γ*G.iWeight P.φ v :=
  (pack_col_aux G P hh hd v).2

private theorem pack_h_pos (G : Grid h) : 0 < h :=
  (sub_pos.mpr (G.strict (show (0 : ℤ) < 0+1 by decide))).trans_le (G.step 0)

theorem packing_row_integrable (G : Grid h) (P : Profile h d γ) (hd : 0 ≤ d) (x : ℝ) :
    IntervalIntegrable (G.iWeight P.φ) volume (G.left x) (x+d) :=
  (pack_row_aux G P (pack_h_pos G) hd x).1

theorem packing_col_integrable (G : Grid h) (P : Profile h d γ) (hd : 0 ≤ d) (v : ℝ) :
    IntervalIntegrable (G.oWeight P.φ) volume (v-d) (G.right v) :=
  (pack_col_aux G P (pack_h_pos G) hd v).1

end JFI
