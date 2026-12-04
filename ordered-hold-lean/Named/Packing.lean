import Named.PackingArc
import WeightedAB.Prefix
import JFI.Grid

open Set MeasureTheory
noncomputable section
namespace JFID

variable {h L α : ℝ} {F : ℝ → ℝ}

private theorem packPos (G : JFI.Grid h) : 0 < h :=
  (sub_pos.mpr (G.strict (show (0 : ℤ) < 0+1 by decide))).trans_le (G.step 0)

/-- Up to the right endpoint, the physical cell is a translation of the terminal
portion of the template. This works for a partial or full cell. -/
private theorem packCell (G : JFI.Grid h) (hi : IntegrableOn F (Ioo 0 h))
    (k : ℤ) {t : ℝ} (hl : G.node k ≤ t) (hr : t ≤ G.node (k+1)) :
    IntervalIntegrable (fun z => F (h+z-G.right z)) volume (G.node k) t ∧
    (∫ z in G.node k..t, F (h+z-G.right z)) =
      ∫ z in h-(G.node (k+1)-G.node k)..h-(G.node (k+1)-G.node k)+(t-G.node k), F z := by
  let c := h-G.node (k+1)
  have hEq : EqOn (fun z => F (h+z-G.right z)) (fun z => F (z+c)) (uIoo (G.node k) t) := by
    rw [uIoo_of_le hl]
    intro z hz
    have hz' := (G.cell_eq_iff z k).mpr ⟨hz.1.le, hz.2.trans_le hr⟩
    dsimp only
    rw [JFI.Grid.right, hz']
    congr 1; dsimp only [c]; ring
  have ha : 0 ≤ G.node k+c := by dsimp only [c]; linarith [G.step k]
  have hb : t+c ≤ h := by dsimp only [c]; linarith
  have int := (packSubInt hi ha (add_le_add_left hl c) hb).comp_add_right c
  simp only [add_sub_cancel_right] at int
  refine ⟨int.congr_uIoo hEq.symm, ?_⟩
  rw [intervalIntegral.integral_congr_uIoo hEq, intervalIntegral.integral_comp_add_right]
  dsimp only [c]; congr 1 <;> ring

private theorem packFromNode (G : JFI.Grid h) (hi : IntegrableOn F (Ioo 0 h))
    (hm : AntitoneOn F (Ioo 0 h)) (t : ℝ) (i : ℤ) (hit : i ≤ G.cell t) :
    IntervalIntegrable (fun z => F (h+z-G.right z)) volume (G.node i) t ∧
    (∫ z in G.node i..t, F (h+z-G.right z)) ≤ ∫ z in 0..t-G.node i, packPeriod h F z := by
  have hh := packPos G
  induction i, hit using Int.leInductionDown with
  | base =>
    let k := G.cell t
    have hl : G.node k ≤ t := (G.here t).1
    have hr : t ≤ G.node (k+1) := (G.here t).2.le
    obtain ⟨ht, e⟩ := packCell G hi k hl hr
    have hw := G.step k
    have hs := sub_nonneg.mpr hl
    have bound := packShift hi hm (a := 0) (b := h-(G.node (k+1)-G.node k))
      (w := t-G.node k) hs le_rfl (by linarith) (by linarith)
    rw [zero_add] at bound
    refine ⟨ht, e.le.trans (bound.trans_eq ?_)⟩
    exact (packPeriodSingle hh le_rfl hs (by linarith)).symm
  | pred k hkt ih =>
    have hk : G.node (k-1) ≤ G.node k := G.strict.monotone (by omega)
    obtain ⟨prev, e⟩ := packCell G hi (k-1) hk (by simp)
    have hw := G.step (k-1)
    simp only [sub_add_cancel] at e hw
    obtain ⟨next, b⟩ := ih
    have arc := packArc hh hi hm (t-G.node k) ⟨sub_nonneg.mpr hk, hw⟩
    have adj := intervalIntegral.integral_add_adjacent_intervals
      (packPeriodInt hh hi 0 (t-G.node k)) (packPeriodInt hh hi (t-G.node k) (t-G.node (k-1)))
    rw [show t-G.node k+(G.node k-G.node (k-1)) = t-G.node (k-1) by ring] at arc
    refine ⟨prev.trans next, ?_⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals prev next, e, ← adj, add_comm]
    exact add_le_add b arc

/-- Every unweighted prefix, measured from the designated boundary. -/
theorem lemmaTwo_grid_prefix (G : JFI.Grid h) (i : ℤ) (hi : IntegrableOn F (Ioo 0 h))
    (hm : AntitoneOn F (Ioo 0 h)) (hL : 0 ≤ L) :
    IntervalIntegrable (fun v => F (h+v+G.node i-G.right (v+G.node i))) volume 0 L ∧
    (∫ v in 0..L, F (h+v+G.node i-G.right (v+G.node i))) ≤ ∫ v in 0..L, F (JFI.phase h v) := by
  obtain ⟨int, b⟩ := packFromNode G hi hm (L+G.node i) i
    ((G.le_cell_iff _ _).mpr (le_add_of_nonneg_left hL))
  have p := int.comp_add_right (G.node i)
  simp only [sub_self, add_sub_cancel_right] at p b
  constructor
  · simpa only [add_assoc h] using p
  · simp_rw [add_assoc h]
    rw [show (∫ v in 0..L, F (h+(v+G.node i)-G.right (v+G.node i))) =
      ∫ z in G.node i..L+G.node i, F (h+z-G.right z) by
        simpa only [zero_add] using intervalIntegral.integral_comp_add_right
          (a := 0) (b := L) (fun z => F (h+z-G.right z)) (G.node i)]
    exact b

/-- Integrability on both sides of the manuscript packing inequality (indeed for
any real exponential parameter). -/
theorem lemmaTwo_grid_integrable (G : JFI.Grid h) (i : ℤ) (hi : IntegrableOn F (Ioo 0 h))
    (hm : AntitoneOn F (Ioo 0 h)) (hL : 0 ≤ L) (α : ℝ) :
    IntervalIntegrable (fun v => Real.exp (α*(L-v))*F (h+v+G.node i-G.right (v+G.node i))) volume 0 L ∧
    IntervalIntegrable (fun v => Real.exp (α*(L-v))*F (JFI.phase h v)) volume 0 L :=
  ⟨(lemmaTwo_grid_prefix G i hi hm hL).1.continuousOn_mul (by fun_prop),
    (packPeriodInt (packPos G) hi 0 L).continuousOn_mul (by fun_prop)⟩

/-- Lemma 2, in the physical (decreasing-template) orientation. No sign or endpoint
bound on `F` is needed. -/
theorem lemmaTwo_grid (G : JFI.Grid h) (i : ℤ) (hi : IntegrableOn F (Ioo 0 h))
    (hm : AntitoneOn F (Ioo 0 h)) (hL : 0 ≤ L) (ha : 0 ≤ α) :
    (∫ v in 0..L, Real.exp (α*(L-v))*F (h+v+G.node i-G.right (v+G.node i))) ≤
      ∫ v in 0..L, Real.exp (α*(L-v))*F (JFI.phase h v) :=
  JFIWeighted.prefix_to_exp hL ha (lemmaTwo_grid_prefix G i hi hm hL).1
    (packPeriodInt (packPos G) hi 0 L) (fun _ hu => (lemmaTwo_grid_prefix G i hi hm hu.1).2)

end JFID
