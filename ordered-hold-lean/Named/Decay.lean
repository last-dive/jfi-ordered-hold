import Named.Energy
import Named.Storage
import Named.Blocks
import Named.Startup
import Named.LMIQuad
import Named.Radii

open Set MeasureTheory Matrix
noncomputable section
namespace JFID.CL

variable {m : ℕ} {n : Fin m → ℕ}

/-- The actual solutions satisfy the finite-horizon storage bound. This uses
local square integrability only; there is no infinite-energy or stability premise. -/
theorem closed_bound (B : Budget m) (C D P : Mat n) (R : Weights n) (γ : Fin m → ℝ)
    {α : ℝ} (ha : 0≤α) (hP : P.PosDef) (hR : ∀ i, (R i).PosDef)
    (hg : ∀ i, radius B α ha i ≤ γ i) (hL : (-lmi C D P R γ α).PosDef) : StateBound C D B α := by
  obtain ⟨a,ha',b,hb,stor⟩ := storage_bounds hP
  obtain ⟨c,hc,start⟩ := start_cost B n C D R α ha
  refine ⟨1 + Real.sqrt ((b+c)/a), by positivity, ?_⟩
  intro S hS x0 u x hx T hT
  apply bound_of_storage ha' hb hc stor
  rw [storage_balance C D P hP α S x0 u x hx hT]
  apply (supply_integrate hT (flowV_integrable_on C D P α S u x hT (hx.1.mono Icc_subset_Ici_self))
    (scaled_block_int R γ _ hT (fun j => loc_Yw α C D S u x hx.1 j T hT))
    (block_energy_int R _ hT (fun j => loc_Vw α S u x hx.1 j T hT)) _
    (hard_blocks C D R γ hR ha hg S x0 u x hx hT)).trans (start S hS x0 u x hx T hT)
  intro t _
  simpa only [Yw_eq] using lmi_diss C D P R γ α hP hL (Xw α x t) (Vw α S u x t)

end JFID.CL
