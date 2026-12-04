import Phase2.Model
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Data.Matrix.ColumnRowPartitioned

noncomputable section
namespace JFI180
open Matrix
open scoped Matrix

namespace Eq101
abbrev M2 := Matrix (Fin 2) (Fin 2) ℝ
abbrev Ports := Fin 2 ⊕ Fin 2

def A : M2 := !![-2, -1; 14/5, 4]
def B : M2 := 1
def K : M2 := !![-1, 0; 0, -23/5]
def D : M2 := B * K
def C : M2 := A + B * K
def Y : Matrix (Fin 2) Ports ℝ := fromCols C D

def vec (x : State) : Fin 2 → ℝ := ![x.1, x.2]
def ports (x e : State) : Ports → ℝ := Sum.elim (vec x) (vec e)

private theorem D_entries : D = K := by simp [D, B]
private theorem C_entries : C = !![-3, -1; 14/5, -3/5] := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [C, B, K, A]

theorem plant_mulVec (x u : State) : A *ᵥ vec x + D *ᵥ vec u = vec (plant x u) := by
  funext i; fin_cases i <;> simp [D_entries, A, K, vec, plant] <;> ring

theorem closedY_mulVec (x e : State) : Y *ᵥ ports x e = vec (closedY x e) := by
  rw [Y, ports, fromCols_mulVec_sumElim]
  funext i; fin_cases i <;> simp [C_entries, D_entries, K, vec, closedY] <;> ring

/-- Eq. (70): the error block is `-R` and the positive term is `Yᵀ S Y`
with `Rᵢᵢ = ρᵢ` and `Sᵢᵢ = Gᵢ² ρᵢ`. For the published gains take `Gᵢ = hᵢ + dᵢ`. -/
def lmi (P : M2) (ρ : Fin 2 → ℝ) (G1 G2 : ℝ) : Matrix Ports Ports ℝ :=
  fromBlocks (Cᵀ * P + P * C) (P * D) (Dᵀ * P) (-(diagonal ρ)) +
  Yᵀ * diagonal ![G1^2 * ρ 0, G2^2 * ρ 1] * Y

theorem lmi_symm {P : M2} (h : P.IsSymm) (ρ : Fin 2 → ℝ) (G1 G2 : ℝ) :
    (lmi P ρ G1 G2).IsSymm := by
  change (lmi P ρ G1 G2)ᵀ = _
  simp [lmi, fromBlocks_transpose, transpose_mul, h.eq, Matrix.mul_assoc, add_comm]

def sym2 (p q b : ℝ) : M2 := !![p,q;q,b]

/-- Exact evaluation on `[x;e]`, before imposing any sign constraints. -/
theorem lmi_eval (p q b : ℝ) (ρ : Fin 2 → ℝ) (G1 G2 : ℝ) (x e : State) :
    ports x e ⬝ᵥ (lmi (sym2 p q b) ρ G1 G2 *ᵥ ports x e) = oldQ p q b (ρ 0) (ρ 1) G1 G2 x e := by
  rw [lmi, add_mulVec, dotProduct_add, ← mulVec_mulVec, ← mulVec_mulVec,
    dotProduct_transpose_mulVec, closedY_mulVec]
  rw [fromBlocks_mulVec, ports, sumElim_dotProduct_sumElim]
  simp [C_entries, D_entries, K, vec, oldQ, closedY, sym2, mulVec, mul_apply, dotProduct,
    Fin.sum_univ_two, diagonal_apply]; ring

private theorem port_zero (x e : State) : ports x e = 0 ↔ x = 0 ∧ e = 0 := by
  constructor
  · intro h
    exact ⟨Prod.ext (congrFun h (.inl 0)) (congrFun h (.inl 1)),
      Prod.ext (congrFun h (.inr 0)) (congrFun h (.inr 1))⟩
  · rintro ⟨rfl,rfl⟩; funext i; rcases i with i|i <;> fin_cases i <;> rfl

private theorem port_surj (z : Ports → ℝ) : ∃ x e : State, ports x e = z := by
  refine ⟨(z (.inl 0),z (.inl 1)), (z (.inr 0),z (.inr 1)), ?_⟩
  funext i; rcases i with i|i <;> fin_cases i <;> rfl

private theorem sym2_posDef {p q b : ℝ} (hp : 0 < p) (hd : 0 < p*b-q^2) :
    (sym2 p q b).PosDef := by
  apply posDef_iff_dotProduct_mulVec.mpr
  constructor
  · rw [isHermitian_iff_isSymm]; ext i j; fin_cases i <;> fin_cases j <;> rfl
  · intro v hv
    simp [sym2, mulVec, dotProduct, Fin.sum_univ_two]
    by_cases h1 : v 1 = 0
    · have h0 : v 0 ≠ 0 := by
        intro h0; apply hv; funext i; fin_cases i <;> assumption
      rw [h1]; nlinarith [mul_pos hp (sq_pos_of_ne_zero h0)]
    · have h := add_pos_of_nonneg_of_pos (sq_nonneg (p*v 0 + q*v 1))
          (mul_pos hd (sq_pos_of_ne_zero h1))
      apply pos_of_mul_pos_right (a := p) _ hp.le
      nlinarith only [h]

end Eq101
open Eq101

/-- Feasibility in matrix coordinates, independent of `oldQ` and `StaticCert`.
`P` is an unrestricted real matrix tested by `PosDef`; `ρ` gives both independent
positive entries of the diagonal multiplier. Negative definiteness means `-L ≻ 0`. -/
def MatrixCert (G1 G2 : ℝ) : Prop :=
  ∃ (P : M2) (ρ : Fin 2 → ℝ), P.PosDef ∧ (∀ i, 0 < ρ i) ∧ (-(lmi P ρ G1 G2)).PosDef

private theorem neg_lmi_iff {P : M2} (h : P.IsSymm) (ρ : Fin 2 → ℝ) (G1 G2 : ℝ) :
    (-(lmi P ρ G1 G2)).PosDef ↔ ∀ z ≠ 0, z ⬝ᵥ (lmi P ρ G1 G2 *ᵥ z) < 0 := by
  simp [posDef_iff_dotProduct_mulVec, isHermitian_iff_isSymm, (lmi_symm h ρ G1 G2).neg,
    neg_mulVec, dotProduct_neg]

theorem matrixCert_to_static {G1 G2 : ℝ} : MatrixCert G1 G2 → StaticCert G1 G2 := by
  rintro ⟨P,ρ,hP,hρ,hL⟩
  have hs := isHermitian_iff_isSymm.mp hP.isHermitian
  have h10 : P 1 0 = P 0 1 := congrFun (congrFun hs.eq 0) 1
  have hrep : P = sym2 (P 0 0) (P 0 1) (P 1 1) := by
    ext i j; fin_cases i <;> fin_cases j <;> first | rfl | exact h10
  refine ⟨P 0 0,P 0 1,P 1 1,ρ 0,ρ 1,hP.diag_pos,?_,hρ 0,hρ 1,?_⟩
  · simpa [det_fin_two, h10, pow_two] using hP.det_pos
  · intro x e hxe
    have hn : ports x e ≠ 0 := by rw [Ne, port_zero]; tauto
    have hq := (neg_lmi_iff hs ρ G1 G2).mp hL _ hn
    rw [hrep, lmi_eval] at hq
    exact hq

theorem matrixCert_iff (G1 G2 : ℝ) : MatrixCert G1 G2 ↔ StaticCert G1 G2 := by
  refine ⟨matrixCert_to_static, ?_⟩
  rintro ⟨p,q,b,r,s,hp,hd,hr,hs,hq⟩
  have hP := sym2_posDef hp hd
  refine ⟨sym2 p q b, ![r,s], hP, ?_, ?_⟩
  · intro i; fin_cases i <;> assumption
  · apply (neg_lmi_iff (isHermitian_iff_isSymm.mp hP.isHermitian) _ _ _).mpr
    intro z hz
    obtain ⟨x,e,rfl⟩ := port_surj z
    rw [lmi_eval]; apply hq
    rw [Ne, port_zero] at hz; tauto

end JFI180
