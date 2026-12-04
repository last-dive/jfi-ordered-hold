import JFI.Model

open Set MeasureTheory Filter
open scoped ENNReal Topology
noncomputable section
namespace JFI

variable {h d : ℝ}

theorem Schedule.measurable_graph (S : Schedule h d) :
    MeasurableSet {p : ℝ × ℝ | p.2 ∈ S.window p.1} := by
  change MeasurableSet {p : ℝ × ℝ | ∃ k, S.a k ≤ p.1 ∧ p.1 < S.a (k+1) ∧ S.s k < p.2 ∧ p.2 ≤ p.1}
  rw [ofPred_exists]
  apply MeasurableSet.iUnion; intro k
  exact (measurableSet_le measurable_const measurable_fst).inter <|
    (measurableSet_lt measurable_fst measurable_const).inter <|
    (measurableSet_lt measurable_const measurable_snd).inter (measurableSet_le measurable_snd measurable_fst)

theorem Schedule.window_meas (S : Schedule h d) (t : ℝ) : MeasurableSet (S.window t) :=
  S.measurable_graph.preimage (measurable_prodMk_left (x := t))

theorem Schedule.output_congr (S : Schedule h d) {f g : ℝ → ℝ} (hfg : f =ᵐ[volume] g) :
    S.output f = S.output g := funext fun _ => integral_congr_ae (ae_restrict_of_ae hfg)

theorem Schedule.output_aesm (S : Schedule h d) {f : ℝ → ℝ} (hf : AEStronglyMeasurable f volume) :
    AEStronglyMeasurable (S.output f) volume := by
  let T := {p : ℝ × ℝ | p.2 ∈ S.window p.1}
  have h : AEStronglyMeasurable (T.indicator (fun p : ℝ × ℝ => f p.2)) (volume.prod volume) :=
    hf.comp_snd.indicator S.measurable_graph
  have eq : S.output f = (fun x : ℝ => ∫ y : ℝ, T.indicator (fun p : ℝ × ℝ => f p.2) (x,y)) := by
    funext x
    rw [Schedule.output, ← integral_indicator (S.window_meas x)]
    rfl
  rw [eq]
  exact h.integral_prod_right'

theorem Schedule.window_nonnegative (S : Schedule h d) (t : ℝ) : S.window t ⊆ Icc 0 t := by
  rintro v ⟨k, _, _, hv, hvt⟩
  exact ⟨(S.s0.trans (S.inc.monotone (Nat.zero_le k))).trans hv.le, hvt⟩

theorem Schedule.window_before (S : Schedule h d) {t : ℝ} (ht : t < S.a 0) : S.window t = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro v ⟨k, ha, _⟩
  exact ht.not_ge ((S.ordered (Nat.zero_le k)).trans ha)

theorem Schedule.window_holding (S : Schedule h d) (k : ℕ) {t : ℝ} (ht : t ∈ Ico (S.a k) (S.a (k+1))) :
    S.window t = Ioc (S.s k) t := by
  ext v; constructor
  · rintro ⟨j,hj,hj',hsv,hvt⟩
    have eq : j = k := by
      rcases lt_trichotomy j k with h|h|h
      · exact False.elim (hj'.not_ge ((S.ordered (show j+1 ≤ k by omega)).trans ht.1))
      · exact h
      · exact False.elim (ht.2.not_ge ((S.ordered (show k+1 ≤ j by omega)).trans hj))
    exact ⟨eq ▸ hsv,hvt⟩
  · intro hv; exact ⟨k,ht.1,ht.2,hv.1,hv.2⟩

/-- Extending any input by zero outside the physical half-line does not alter an output. -/
theorem Schedule.output_zero_extend (S : Schedule h d) (f : ℝ → ℝ) :
    S.output ((Ici 0).indicator f) = S.output f := by
  funext t; apply setIntegral_congr_fun (S.window_meas t)
  intro v hv; exact indicator_of_mem (S.window_nonnegative t hv).1 _

end JFI
