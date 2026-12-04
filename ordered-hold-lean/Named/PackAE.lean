import Named.LemmaTwo

open Set MeasureTheory Filter
noncomputable section
namespace JFID

variable {h L α : ℝ} {F H : ℝ → ℝ}

/-- Pull the *conditional* equality back by all the translations at once. No
measurability or agreement of the representatives outside the cell is needed. -/
private theorem translates_ae (e : F =ᵐ[volume.restrict (Ioo 0 h)] H) (c : ℤ → ℝ) :
    ∀ᵐ v ∂volume, ∀ k, v + c k ∈ Ioo 0 h → F (v + c k) = H (v + c k) := by
  apply ae_all_iff.mpr
  intro k
  exact (measurePreserving_add_right volume (c k)).quasiMeasurePreserving.ae
    ((ae_restrict_iff' measurableSet_Ioo).mp e)

/-- The tail pulled back along a short grid cell is independent a.e. of the
open-cell representative. `left_lt_ae` discards the countable node set. -/
theorem grid_fill_congr_ae (G : JFI.Grid h) (e : F =ᵐ[volume.restrict (Ioo 0 h)] H) :
    (fun v => F (h + v - G.right v)) =ᵐ[volume] (fun v => H (h + v - G.right v)) := by
  filter_upwards [translates_ae e (fun k => h - G.node (k+1)), G.left_lt_ae] with v eq hl
  change G.node (G.cell v) < v at hl
  have hu := (G.here v).2
  have hw := G.step (G.cell v)
  change F (h + v - G.node (G.cell v + 1)) = H (h + v - G.node (G.cell v + 1))
  rw [show h + v - G.node (G.cell v + 1) = v + (h - G.node (G.cell v + 1)) by ring]
  exact eq (G.cell v) ⟨by linarith, by linarith⟩

/-- Off the countable period seams, phase selects one of the translations
into the open template. -/
theorem phase_congr_ae (hh : 0 < h) (e : F =ᵐ[volume.restrict (Ioo 0 h)] H) :
    (fun v => F (JFI.phase h v)) =ᵐ[volume] (fun v => H (JFI.phase h v)) := by
  filter_upwards [translates_ae e (fun k => -((k : ℝ) * h)),
    (countable_range (fun k : ℤ => (k : ℝ) * h)).ae_notMem volume] with v eq hn
  have hm := JFI.phase_mem hh v
  have hp : JFI.phase h v ≠ 0 := fun he => hn ⟨⌊v/h⌋, (sub_eq_zero.mp he).symm⟩
  have hi : JFI.phase h v ∈ Ioo 0 h := ⟨lt_of_le_of_ne hm.1 hp.symm, hm.2⟩
  simpa only [JFI.phase, sub_eq_add_neg] using eq ⌊v/h⌋ (by
    simpa only [JFI.phase, sub_eq_add_neg] using hi)

/-- On the time window both physical signals descend to open-cell a.e. classes. -/
theorem packing_congr_ae (hh : 0 < h) (P : Partition h)
    (e : F =ᵐ[volume.restrict (Ioo 0 h)] H) :
    P.fill hh F =ᵐ[volume.restrict (Ioc 0 L)] P.fill hh H ∧
    (fun v => F (JFI.phase h v)) =ᵐ[volume.restrict (Ioc 0 L)] (fun v => H (JFI.phase h v)) :=
  ⟨ae_restrict_of_ae (grid_fill_congr_ae (P.grid hh) e), ae_restrict_of_ae (phase_congr_ae hh e)⟩

/-- Packing for an L¹ class. Only a witness representative must be antitone;
the integrands use the default coercion of `f`, not that witness. -/
theorem lemmaTwo_L1 (hh : 0 < h) (P : Partition h) (f : Lp ℝ 1 (volume.restrict (Ioo 0 h)))
    (hm : ∃ F : ℝ → ℝ, (⇑f) =ᵐ[volume.restrict (Ioo 0 h)] F ∧ AntitoneOn F (Ioo 0 h))
    (hL : 0 ≤ L) (ha : 0 ≤ α) :
    IntervalIntegrable (fun v => Real.exp (α*(L-v))*P.fill hh f v) volume 0 L ∧
    IntervalIntegrable (fun v => Real.exp (α*(L-v))*f (JFI.phase h v)) volume 0 L ∧
    (∫ v in 0..L, Real.exp (α*(L-v))*P.fill hh f v) ≤
      ∫ v in 0..L, Real.exp (α*(L-v))*f (JFI.phase h v) := by
  obtain ⟨F, e, monoF⟩ := hm
  have hi : IntegrableOn F (Ioo 0 h) := (L1.integrable_coeFn f).congr e
  obtain ⟨i₁, i₂, bound⟩ := lemmaTwo hh P F hi monoF hL ha
  obtain ⟨p, q⟩ := packing_congr_ae (L := L) hh P e
  rw [← uIoc_of_le hL] at p q
  have w : (fun v => Real.exp (α*(L-v))) =ᵐ[volume.restrict (uIoc 0 L)]
      (fun v => Real.exp (α*(L-v))) := EventuallyEq.rfl
  have ep := w.mul p
  have eq := w.mul q
  exact ⟨(intervalIntegrable_congr_ae ep).mpr i₁, (intervalIntegrable_congr_ae eq).mpr i₂,
    (intervalIntegral.integral_congr_ae_restrict ep).trans_le
      (bound.trans_eq (intervalIntegral.integral_congr_ae_restrict eq).symm)⟩

end JFID
