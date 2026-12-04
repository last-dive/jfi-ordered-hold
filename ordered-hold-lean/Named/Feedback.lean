import Named.Decay
import Named.Well
import Named.Physical
import Named.LMIOpen

open Set MeasureTheory Matrix
noncomputable section
namespace JFID.CL

variable {m : ℕ} {n : Fin m → ℕ}

/-- Both rate cases in Corollary 4. At zero use openness of the *same* witness
and the exponential inflation of the actual scalar norm, not just boundedness. -/
theorem strict_decay (B : Budget m) (C D P : Mat n) (R : Weights n) (γ : Fin m → ℝ)
    {α : ℝ} (ha : 0≤α) (hP : P.PosDef) (hR : ∀ i, (R i).PosDef)
    (hg : ∀ i, radius B α ha i ≤ γ i) (hL : (-lmi C D P R γ α).PosDef) :
    ∃ ρ > (0:ℝ), (0<α → ρ=α) ∧ StateBound C D B ρ := by
  rcases ha.eq_or_lt with h | h
  · subst α
    have sP := isHermitian_iff_isSymm.mp hP.isHermitian
    have sR := fun i => isHermitian_iff_isSymm.mp (hR i).isHermitian
    obtain ⟨η,hη,perturbed⟩ := lmi_inflate C D P R γ B sP sR hL
    refine ⟨η,hη,fun absurd => (lt_irrefl _ absurd).elim, ?_⟩
    refine closed_bound B C D P R _ hη.le hP hR (fun i => ?_) perturbed
    exact (gain_inflate (B.hh i) (B.hd i) hη.le).trans (mul_le_mul_of_nonneg_left (hg i) (Real.exp_pos _).le)
  · exact ⟨α,h,fun _ => rfl, closed_bound B C D P R γ ha hP hR hg hL⟩

theorem preserves_age_witness (B : Budget m) (C D P : Mat n) (R : Weights n)
    (hP : P.PosDef) (hR : ∀ i, (R i).PosDef)
    (hL : (-lmi C D P R (fun i => B.h i+B.d i) 0).PosDef) :
    (-lmi C D P R (radius B 0 le_rfl) 0).PosDef :=
  lmi_mono C D P R _ _ 0 hP hR (fun i => (JFIC.gain_pos (B.hh i) (B.hd i) le_rfl).le)
    (fun i => gain_age (B.hh i) (B.hd i)) hL

/-- Eq. (14), in the original plant coordinates, with no stability built into
the solution concept. Equality of solutions is only required at t ≥ 0. -/
def PlantSol (A D : Mat n) {B : Budget m} (S : Sched B) (x0 u : Vec n) (x : ℝ → Vec n) : Prop :=
  x 0 = x0 ∧ (∀ T : ℝ, 0≤T → ∀ j : Idx n, AbsolutelyContinuousOnInterval (fun t => x t j) 0 T) ∧
  ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)), HasDerivAt x (A *ᵥ x t + D *ᵥ hold S u x t) t

theorem plant_iff (A D : Mat n) {B : Budget m} (S : Sched B) (x0 u : Vec n) (x : ℝ → Vec n) :
    PlantSol A D S x0 u x ↔ Sol (A+D) D S x0 u x := by
  rw [← physical_iff, Phys, PlantSol]; simp only [rhs_eq_plant]

/-- Raw source/delay arrays satisfying (1) simultaneously produce the advertised legal family. -/
theorem represents_timings (B : Budget m) (s delay : Fin m → ℕ → ℝ) (s0 : ∀ i, 0 ≤ s i 0)
    (gap : ∀ i k, s i (k+1)-s i k ∈ Icc (B.l i) (B.h i))
    (del : ∀ i k, delay i k ∈ Icc (B.δ i) (B.d i)) (ordered : ∀ i, Monotone fun k => s i k + delay i k)
    (start : ∀ i, s i 0 + delay i 0 ∈ Icc (B.h i+B.d i) B.H) :
    ∃ S : Sched B, Legal B S ∧ ∀ i, (S i).s = s i ∧ (S i).a = fun k => s i k + delay i k := by
  choose S hs ha orig using fun i => JFI.of_original_times (B.hl i) (B.hδ i) (s i) (delay i)
    (s0 i) (gap i) (del i) (ordered i) (start i)
  exact ⟨S, orig, fun i => ⟨hs i, ha i⟩⟩

/-- Manuscript Corollary 4: arbitrary link count and block sizes, possibly
independent clocks across blocks, full positive definite weights within blocks.
For the stated decentralized plant take B, K block diagonal; the proof does not
need this restriction or a further Hurwitz assumption once the strict LMI holds. -/
theorem corollaryFour {ι : Type*} [Fintype ι] (budget : Budget m) (A P : Mat n)
    (B : Matrix (Idx n) ι ℝ) (K : Matrix ι (Idx n) ℝ) (R : Weights n)
    (hP : P.PosDef) (hR : ∀ i, (R i).PosDef) :
    let D := B*K
    let C := A+D
    (∀ (α : ℝ) (ha : 0≤α) (γ : Fin m → ℝ), (∀ i, radius budget α ha i ≤ γ i) →
      (-lmi C D P R γ α).PosDef →
      ∃ ρ > (0:ℝ), (0<α → ρ=α) ∧ ∃ L > (0:ℝ), ∀ S : Sched budget, Legal budget S →
        ∀ x0 u : Vec n,
        (∃ x, PlantSol A D S x0 u x ∧ ∀ y, PlantSol A D S x0 u y → EqOn y x (Ici 0)) ∧
        (∀ x, PlantSol A D S x0 u x → ∀ t, 0≤t →
          euc (x t) ≤ L * Real.exp (-ρ*t) * max (euc x0) (euc u))) ∧
    ((-lmi C D P R (fun i => budget.h i+budget.d i) 0).PosDef →
      (-lmi C D P R (radius budget 0 le_rfl) 0).PosDef) := by
  dsimp only
  refine ⟨?_, preserves_age_witness budget _ _ P R hP hR⟩
  intro α ha γ hγ hL
  obtain ⟨ρ,hr,rate,L,hpos,hbound⟩ := strict_decay budget (A+B*K) (B*K) P R γ ha hP hR hγ hL
  refine ⟨ρ,hr,rate,L,hpos,?_⟩
  intro S hs x0 u
  obtain ⟨x,hx,unique⟩ := wellposed (A+B*K) (B*K) S x0 u
  refine ⟨⟨x,(plant_iff _ _ _ _ _ _).2 hx,fun y hy => unique y ((plant_iff _ _ _ _ _ _).1 hy)⟩,?_⟩
  exact fun y hy => hbound S hs x0 u y ((plant_iff _ _ _ _ _ _).1 hy)

end JFID.CL
