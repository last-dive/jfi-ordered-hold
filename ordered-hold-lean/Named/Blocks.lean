import Named.BlocksWindow
import Named.ScalarPort
import Named.Hold

noncomputable section
open Set MeasureTheory Matrix
namespace JFID.CL

variable {m : ℕ} {n : Fin m → ℕ} {B : Budget m} {α T : ℝ}

/-- Hard finite-horizon bound in the physical block metric. Each row of a
Gram factor inherits the actual block's schedule, including its startup. -/
theorem hard_blocks_psd (C D : Mat n) (R : Weights n) (γ : Fin m → ℝ)
    (hR : ∀ i, (R i).PosSemidef) (ha : 0 ≤ α) (hγ : ∀ i, radius B α ha i ≤ γ i)
    (S : Sched B) (x0 u : Vec n) (x : ℝ → Vec n) (hsol : Sol C D S x0 u x) (hT : 0 ≤ T) :
    (∫ t in 0..T, bquad R (Vw α S u x t)) ≤
      (∫ t in 0..T, gquad R γ (Yw α C D S u x t)) + ∫ t in 0..T, bquad R (startVec α S u x t) := by
  obtain ⟨Q, hQ⟩ := blocks_gram R hR
  have hV := fun j => loc_Vw α S u x hsol.1 j T hT
  have hY := fun j => loc_Yw α C D S u x hsol.1 j T hT
  have hA := fun j => loc_start α S u x hsol.1 j T hT
  have hf := fun j => loc_rhs C D S u x hsol.1 j T hT
  have hint := rhs_integrable_on C D S u x hT (hsol.1.mono Icc_subset_Ici_self)
  have step (i : Fin m) (k : Fin (n i)) := blockRow_hard_of_port hsol hT hint i (Q i k) (γ i) hV hA
    (hard_port (B.hh i) (B.hd i) ha hT (S i) (hγ i) _ (blockRow_memLp i (Q i k) hf))
  have eV := blocks_integral_rows hQ (fun _ => 1) hT hV
  have eY := blocks_integral_rows hQ (fun i => γ i ^ 2) hT hY
  have eA := blocks_integral_rows hQ (fun _ => 1) hT hA
  simp only [one_mul] at eA eV
  unfold bquad gquad
  rw [eV, eY, eA, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun k _ => step i k

theorem hard_blocks (C D : Mat n) (R : Weights n) (γ : Fin m → ℝ)
    (hR : ∀ i, (R i).PosDef) (ha : 0 ≤ α) (hγ : ∀ i, radius B α ha i ≤ γ i)
    (S : Sched B) (x0 u : Vec n) (x : ℝ → Vec n) (hsol : Sol C D S x0 u x) (hT : 0 ≤ T) :
    (∫ t in 0..T, bquad R (Vw α S u x t)) ≤
      (∫ t in 0..T, gquad R γ (Yw α C D S u x t)) + ∫ t in 0..T, bquad R (startVec α S u x t) :=
  hard_blocks_psd C D R γ (fun i => (hR i).posSemidef) ha hγ S x0 u x hsol hT

end JFID.CL
