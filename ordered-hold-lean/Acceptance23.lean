import Named.Main
import PaperInterfaces
import Named.ProofTests
import Named.ClosedTests

open Set MeasureTheory Module.End JFID PaperInterfaces
open scoped Matrix
noncomputable section
namespace NamedClient

/-- The positive-window convention on the Euclidean-valued Bochner space. -/
def vectorWindow (n : ℕ) {h d α : ℝ} (hh : 0 < h) (hd : 0 ≤ d) (ha : 0 ≤ α)
    (S : JFI.Schedule h d) : VecHalfL2 n →L[ℝ] VecHalfL2 n := -vecLink n hh hd ha S

/-- One conull set per input, simultaneously for startup and every packet interval. -/
theorem vector_action {n : ℕ} {h d α : ℝ} (hh : 0 < h) (hd : 0 ≤ d) (ha : 0 ≤ α)
    (S : JFI.Schedule h d) (f : VecHalfL2 n) : ∀ᵐ t ∂volume.restrict (Ici 0),
    (t < S.a 0 → vectorWindow n hh hd ha S f t = 0) ∧
    ∀ k, t ∈ Ico (S.a k) (S.a (k+1)) → vectorWindow n hh hd ha S f t =
      ∫ v in S.s k..t, Real.exp (α*(t-v)) • f v := by
  filter_upwards [JFID.vec_protocol hh hd ha S f, Lp.coeFn_neg (vecLink n hh hd ha S f)] with t act neg
  have eq : vectorWindow n hh hd ha S f t = -(vecLink n hh hd ha S f t) := neg
  exact ⟨fun ht => by rw [eq, act.1 ht, neg_zero], fun k hk => by rw [eq, act.2 k hk, neg_neg]⟩

/-- The same attained number for the positive scalar window, the largest actual
cell eigenvalue, and every positive-dimensional common-clock vector window. -/
theorem extrema {h d ℓ δ H α : ℝ} (hl : 0 < ℓ) (lh : ℓ ≤ h) (hδ : 0 ≤ δ)
    (δd : δ ≤ d) (hH : h+d ≤ H) (ha : 0 ≤ α) :
    let hh := hl.trans_le lh; let hd := hδ.trans δd
    let U := JFI.uniform h d hh hd
    let A := {S : JFI.Schedule h d | JFI.Original ℓ δ H S}
    let W := paperWindow hh hd ha
    let b := ‖W U‖; let K := cellK hh hd ha
    (∀ S, W S = -JFIWeighted.weightedHalfLink hh hd ha S) ∧ U ∈ A ∧
    (∀ S ∈ A, ‖W S‖ ≤ b) ∧ IsGreatest ((fun S => ‖W S‖) '' A) b ∧
    (∀ f : CellSpace h, ∀ᵐ u ∂volume.restrict (Ioo 0 h), K f u =
      ∫ w in Ioo 0 h, (∑ j ∈ Finset.range ⌊(u+w+d)/h⌋₊,
        Real.exp (α*(u+w+d-((j:ℝ)+1)*h))) * f w) ∧
    IsCompactOperator K ∧ IsSelfAdjoint K ∧
    IsGreatest {s : ℝ | HasEigenvalue K.toLinearMap s} b ∧ ‖K‖ = b ∧
    ∀ n : ℕ, 0 < n → (∀ S, ‖vectorWindow n hh hd ha S‖ = ‖W S‖) ∧
      IsGreatest ((fun S => ‖vectorWindow n hh hd ha S‖) '' A) b := by
  obtain ⟨hU, mx, act, compact, adj, eig, normK, vec⟩ := JFID.theoremOne hl lh hδ δd hH ha
  dsimp only
  simp only [paperWindow, vectorWindow, norm_neg]
  exact ⟨fun _ => trivial, hU, fun S hs => mx.2 ⟨S, hs, rfl⟩, mx, act, compact, adj, eig, normK, vec⟩

/-- Only a representative on the open cell needs to be antitone. The formula
on each raw cell describes the fill of the chosen L¹ coercion itself. -/
theorem packing {h L α : ℝ} (hh : 0 < h) (P : Partition h)
    (f : Lp ℝ 1 (volume.restrict (Ioo 0 h)))
    (hm : ∃ F : ℝ → ℝ, (⇑f) =ᵐ[volume.restrict (Ioo 0 h)] F ∧ AntitoneOn F (Ioo 0 h))
    (hL : 0 ≤ L) (ha : 0 ≤ α) :
    (∀ k : ℕ, ∀ v ∈ Ico (P.node k) (P.node (k+1)),
      P.fill hh f v = f (h-(P.node (k+1)-P.node k)+(v-P.node k))) ∧
    IntervalIntegrable (fun v => Real.exp (α*(L-v))*P.fill hh f v) volume 0 L ∧
    IntervalIntegrable (fun v => Real.exp (α*(L-v))*f (JFI.phase h v)) volume 0 L ∧
    (∫ v in 0..L, Real.exp (α*(L-v))*P.fill hh f v) ≤
      ∫ v in 0..L, Real.exp (α*(L-v))*f (JFI.phase h v) :=
  ⟨fun k _ hv => P.fill_on_cell hh f k hv, JFID.lemmaTwo_L1 hh P f hm hL ha⟩

/-- Literal unweighted residual, including the endpoint π/4, in the paper norm. -/
theorem root {h d ℓ δ H : ℝ} (hl : 0 < ℓ) (lh : ℓ ≤ h) (hδ : 0 ≤ δ)
    (δd : δ ≤ d) (hH : h+d ≤ H) :
    let m := ⌊d/h⌋₊; let β := d/h - (m:ℝ)
    let ok := fun z => z ∈ Ioc 0 (Real.pi/4) ∧
      2*((m:ℝ)+1)*Real.sin z - Real.cos z - Real.sin ((1-2*β)*z) = 0
    let gains := (fun S => ‖paperWindow (hl.trans_le lh) (hδ.trans δd) (le_refl (0:ℝ)) S‖) ''
      {S : JFI.Schedule h d | JFI.Original ℓ δ H S}
    (∃! z, ok z) ∧ ∀ z, ok z → IsGreatest gains (h/(2*z)) ∧ sSup gains = h/(2*z) := by
  obtain ⟨unique, values⟩ := JFID.theoremThree hl lh hδ δd hH
  refine ⟨unique, fun z hz => ?_⟩
  obtain ⟨mx, _, _⟩ := values z hz
  simpa only [paperWindow, norm_neg, JFIWeighted.half_zero] using And.intro mx mx.csSup_eq

open JFID.CL Matrix

/-- Only the storage term sees the shifted dynamics F. The output feeding the
radius-weighted term is the unshifted physical derivative row [C D]. -/
theorem paper_matrix {m : ℕ} {n : Fin m → ℕ} (C D P : Mat n) (R : Weights n)
    (γ : Fin m → ℝ) (α : ℝ) :
    let F := C + α • (1 : Mat n); let Y := fromCols C D
    lmi C D P R γ α = fromBlocks (Fᵀ*P+P*F) (P*D) (Dᵀ*P) (-blockDiagonal' R) +
      Yᵀ * blockDiagonal' (fun i => (γ i ^ 2) • R i) * Y := rfl

/-- The certificate radius is the norm at the paper maximizer (not a new bound). -/
theorem paper_radius {m : ℕ} (b : Budget m) (α : ℝ) (ha : 0 ≤ α) :
    (fun i => ‖paperWindow (b.hh i) (b.hd i) ha (JFI.uniform _ _ (b.hh i) (b.hd i))‖) =
      radius b α ha := by
  funext i
  exact norm_neg _

/-- PlantSol is the locally absolutely continuous solution of x' = A x + BK hold,
with x(0)=x0 and independent initial packet u. The bound below uses the actual
Euclidean norm, uniformly over legal clocks. The last implication keeps P and R. -/
theorem feedback {m : ℕ} (hm : 0 < m) {n : Fin m → ℕ} {ι : Type*} [Fintype ι]
    (ℓ h δ d : Fin m → ℝ) (hl : ∀ i, 0 < ℓ i) (lh : ∀ i, ℓ i ≤ h i)
    (hδ : ∀ i, 0 ≤ δ i) (δd : ∀ i, δ i ≤ d i) (A P : Mat n)
    (B : Matrix (Idx n) ι ℝ) (K : Matrix ι (Idx n) ℝ) (R : Weights n)
    (hP : P.PosDef) (hR : ∀ i, (R i).PosDef) :
    let b := CL.paperBudget hm ℓ h δ d hl lh hδ δd
    let D := B*K; let C := A+D
    let r := fun (α : ℝ) (ha : 0 ≤ α) (i : Fin m) =>
      ‖paperWindow (b.hh i) (b.hd i) ha (JFI.uniform _ _ (b.hh i) (b.hd i))‖
    let N := fun v : Vec n => ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Idx n))‖
    b.H = Finset.univ.sup' ⟨⟨0,hm⟩, Finset.mem_univ _⟩ (fun i => h i+d i) ∧
    (∀ α (ha : 0 ≤ α) (γ : Fin m → ℝ), (∀ i, r α ha i ≤ γ i) →
      (-lmi C D P R γ α).PosDef → ∃ ρ > (0:ℝ), (0 < α → ρ = α) ∧ ∃ L > (0:ℝ),
      ∀ S : Sched b, Legal b S → ∀ x0 u : Vec n,
        (∃ x, PlantSol A D S x0 u x ∧ ∀ y, PlantSol A D S x0 u y → EqOn y x (Ici 0)) ∧
        (∀ x, PlantSol A D S x0 u x → ∀ t, 0 ≤ t →
          N (x t) ≤ L * Real.exp (-ρ*t) * max (N x0) (N u))) ∧
    ((-lmi C D P R (fun i => h i+d i) 0).PosDef → (-lmi C D P R (r 0 le_rfl) 0).PosDef) := by
  let b := CL.paperBudget hm ℓ h δ d hl lh hδ δd
  obtain ⟨cert, keep⟩ := CL.corollaryFour b A P B K R hP hR
  refine ⟨rfl, ?_, ?_⟩
  · intro α ha γ hγ hL
    have hr := paper_radius b α ha
    have hg (i) := (congrFun hr i).ge.trans (hγ i)
    simpa only [euc_eq_norm] using cert α ha γ hg hL
  · intro age
    have h := keep age
    rw [← paper_radius b 0 le_rfl] at h
    exact h

end NamedClient
