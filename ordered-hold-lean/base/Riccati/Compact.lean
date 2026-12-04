import Riccati.CompactBounds
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.MetricSpace.UniformConvergence

open Set Filter MeasureTheory JFIWeighted
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace JFIC
open CompactAux

/-- After the exponential prefactor is removed, all the primitives lie in a
single bounded, 1-Lipschitz family on the compact cell. -/
private theorem prim_subseq {h d α : ℝ} (hh : 0 < h) (hd : 0 ≤ d) (ha : 0 ≤ α)
    {F : ℕ → ℝ → ℝ} (hg : ∀ i, Good h (F i)) (hn : ∀ i, F i h = 1) :
    ∃ g : (Icc 0 h) →ᵇ ℝ, ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ x : Icc 0 h,
      Tendsto (fun i => prim h α (F (φ i)) (d+x)) atTop (𝓝 (g x)) := by
  let P : ℕ → (Icc 0 h →ᵇ ℝ) := fun i => BoundedContinuousFunction.mkOfCompact
    ⟨_, (prim_lipschitz hh hd ha (hg i) (hn i)).continuous⟩
  have hEq : Equicontinuous ((↑) : range P → (Icc 0 h) → ℝ) := by
    apply UniformEquicontinuous.equicontinuous
    apply LipschitzWith.uniformEquicontinuous _ 1
    rintro ⟨_, i, rfl⟩
    exact prim_lipschitz hh hd ha (hg i) (hn i)
  have hc := BoundedContinuousFunction.arzela_ascoli (Icc (-(d+h)) (d+h)) isCompact_Icc
    (range P) (by
      rintro _ x ⟨i, rfl⟩
      have H := (abs_le.mp (prim_bound hh ha (hg i) (hn i) (add_nonneg hd x.2.1)))
      exact ⟨(neg_le_neg (add_le_add_right x.2.2 d)).trans H.1, H.2.trans (add_le_add_right x.2.2 d)⟩) hEq
  obtain ⟨g, _, φ, hφ, hconv⟩ := hc.tendsto_subseq (fun i => subset_closure (mem_range_self i))
  exact ⟨g, φ, hφ, fun x => ((BoundedContinuousFunction.lipschitz_eval_const x).continuous.tendsto g).comp hconv⟩

/-- Compactness bridge from arbitrarily accurate normalized profiles to an exact
normalized nonnegative monotone cell eigenfunction. -/
theorem compact_eigen {h d α b : ℝ} (hh : 0<h) (hd : 0≤d) (ha : 0≤α) (hb : 0<b)
    (H : ∀ n : ℕ, Approx h d α b n) :
    ∃ f : ℝ → ℝ, Good h f ∧ f h = 1 ∧ ∀ x ∈ Icc 0 h, cell h d α f x = b*f x := by
  classical
  choose F hg hn herr using H
  obtain ⟨g, φ, hφ, hp⟩ := prim_subseq hh hd ha hg hn
  let G (x : Icc 0 h) : ℝ := Real.exp (α*(d+x)) * g x
  let f (x : ℝ) : ℝ := if hx : x ∈ Icc 0 h then G ⟨x,hx⟩ / b else 0
  have he {x : ℝ} (hx : x ∈ Icc 0 h) : f x = G ⟨x,hx⟩ / b := dif_pos hx
  have hcell (x : Icc 0 h) : Tendsto (fun i => cell h d α (F (φ i)) x) atTop (𝓝 (G x)) := by
    simpa only [cell, wprim_factor, prim, weight, G] using
      (hp x).const_mul (Real.exp (α*(d+x)))
  have hF (x : ℝ) (hx : x ∈ Icc 0 h) : Tendsto (fun i => F (φ i) x) atTop (𝓝 (f x)) := by
    have hdiff : Tendsto (fun i => cell h d α (F (φ i)) x - b*F (φ i) x) atTop (𝓝 0) := by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      exact squeeze_zero (fun _ => norm_nonneg _) (fun i => herr (φ i) x hx)
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop)
    have hc := ((hcell ⟨x,hx⟩).sub hdiff).div_const b
    simpa [he hx, hb.ne', sub_sub_cancel] using hc
  have htop : h ∈ Icc 0 h := ⟨hh.le, le_rfl⟩
  refine ⟨f, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    change Continuous (fun x : Icc 0 h => f x)
    simp only [he (Subtype.property _)]
    dsimp [G]
    fun_prop
  · intro x hx y hy hxy
    exact le_of_tendsto_of_tendsto' (hF x hx) (hF y hy) (fun i => (hg (φ i)).mono hx hy hxy)
  · intro x hx
    exact ge_of_tendsto' (hF x hx) (fun i => (hg (φ i)).nn x hx)
  · exact tendsto_nhds_unique (hF h htop) (by simpa only [hn] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1)))
  · intro x hx
    have hp' := prim_limit hh ha (fun i => hg (φ i)) (fun i => hn (φ i)) hF (add_nonneg hd hx.1)
    have heq := tendsto_nhds_unique hp' (hp ⟨x,hx⟩)
    rw [cell, wprim_factor, he hx]
    change Real.exp (α*(d+x)) * prim h α f (d+x) = b * (G ⟨x,hx⟩ / b)
    rw [heq]
    dsimp [G]
    field_simp [hb.ne']

end JFIC
