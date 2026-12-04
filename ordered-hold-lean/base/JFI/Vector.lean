import JFI.Model
import JFI.Window
import JFI.Operator
import JFI.Sharp

open Set MeasureTheory Filter
open scoped ENNReal
noncomputable section
namespace JFI

/-- Finite Hilbert direct sum, with the Euclidean (not the sup) norm. -/
abbrev VectorSignals (n : ℕ) := PiLp 2 (fun _ : Fin n => SignalL2)
abbrev PacketVector (n : ℕ) := EuclideanSpace ℝ (Fin n)

variable {h d : ℝ} {n : ℕ}

/-- All components use the *same* packet sequence. -/
def vectorLink (n : ℕ) (hh : 0 < h) (hd : 0 ≤ d) (S : Schedule h d) :
    VectorSignals n →L[ℝ] VectorSignals n :=
  ((PiLp.continuousLinearEquiv 2 ℝ _).symm :
    (Fin n → SignalL2) ≃L[ℝ] VectorSignals n).toContinuousLinearMap.comp <|
      ContinuousLinearMap.pi fun i => (link hh hd S).comp (PiLp.proj 2 _ i)

@[simp] theorem vectorLink_apply (hh : 0 < h) (hd : 0 ≤ d) (S : Schedule h d)
    (x : VectorSignals n) (i : Fin n) : vectorLink n hh hd S x i = link hh hd S (x i) := rfl

/-- Upper bound by summing squares; reverse bound by driving just one component. -/
theorem norm_vectorLink (hn : n ≠ 0) (hh : 0 < h) (hd : 0 ≤ d) (S : Schedule h d) :
    ‖vectorLink n hh hd S‖ = ‖link hh hd S‖ := by
  let T := link hh hd S
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T)
    intro x
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
    rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [← mul_pow]
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
      (T.le_opNorm (x i))
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro x
    let i : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
    have he : vectorLink n hh hd S (PiLp.single 2 i x) = PiLp.single 2 i (T x) := by
      ext1 j
      by_cases hj : j = i <;> simp [hj, T]
    have hb := (vectorLink n hh hd S).le_opNorm (PiLp.single 2 i x)
    simpa only [he, PiLp.norm_single] using hb

/-- The physical Bochner window integral, before quotienting by a.e. equality. -/
def Schedule.vectorOutput (S : Schedule h d) (f : ℝ → PacketVector n) (t : ℝ) : PacketVector n :=
  ∫ v in S.window t, f v

/-- Removing negative-time input never changes any physical output. -/
theorem Schedule.vectorOutput_zero_extend (S : Schedule h d) (f : ℝ → PacketVector n) :
    S.vectorOutput ((Ici 0).indicator f) = S.vectorOutput f := by
  funext t
  apply setIntegral_congr_fun (S.window_meas t)
  intro v hv
  exact indicator_of_mem (S.window_nonnegative t hv).1 _

theorem Schedule.vectorOutput_apply (S : Schedule h d) {f : ℝ → PacketVector n}
    (hf : MemLp f 2 volume) (t : ℝ) (i : Fin n) :
    S.vectorOutput f t i = S.output (fun v => f v i) t := by
  have : IsFiniteMeasure (volume.restrict (S.window t)) :=
    isFiniteMeasure_restrict.mpr (S.window_volume_lt_top t).ne
  have hi : IntegrableOn f (S.window t) := (hf.restrict _).integrable (by norm_num)
  exact ((EuclideanSpace.proj i : PacketVector n →L[ℝ] ℝ).integral_comp_comm hi).symm

/-- Coordinate representation of a physical vector-valued input. -/
def vectorChannels (f : ℝ → PacketVector n) (hf : MemLp f 2 volume) : VectorSignals n :=
  WithLp.toLp 2 fun i => ((EuclideanSpace.proj i : PacketVector n →L[ℝ] ℝ).comp_memLp' hf).toLp _

theorem vectorChannels_ae {f : ℝ → PacketVector n} (hf : MemLp f 2 volume) (i : Fin n) :
    ⇑(vectorChannels f hf i) =ᵐ[volume] fun t => f t i :=
  ((EuclideanSpace.proj i : PacketVector n →L[ℝ] ℝ).comp_memLp' hf).coeFn_toLp

/-- Conversely, every direct-sum input is represented by a physical vector signal. -/
theorem vectorChannels_onto (x : VectorSignals n) :
    ∃ (f : ℝ → PacketVector n) (hf : MemLp f 2 volume), vectorChannels f hf = x := by
  let f (t : ℝ) : PacketVector n := WithLp.toLp 2 (fun i => x i t)
  have hf : MemLp f 2 volume := MemLp.of_eval_piLp (fun i => Lp.memLp (x i))
  refine ⟨f, hf, ?_⟩
  ext1 i
  exact Lp.ext (vectorChannels_ae hf i)

/-- The diagonal L² operator realizes the physical vector window, simultaneously a.e.
    in all coordinates. The integral/projection identity itself holds at every time. -/
theorem vectorLink_ae (hh : 0 < h) (hd : 0 ≤ d) (S : Schedule h d)
    {f : ℝ → PacketVector n} (hf : MemLp f 2 volume) :
    ∀ᵐ t ∂volume, ∀ i, (vectorLink n hh hd S (vectorChannels f hf) i) t = S.vectorOutput f t i := by
  apply ae_all_iff.mpr
  intro i
  have he := S.toOperator_ae ((two_sided hh hd (sharpRoot_spec hh hd)).1 S) (vectorChannels f hf i)
  rw [S.output_congr (vectorChannels_ae hf i)] at he
  filter_upwards [he] with t ht
  rw [S.vectorOutput_apply hf]
  exact ht

/-- Squared Euclidean energy of an actual vector-valued signal. -/
def vectorEnergy (f : ℝ → PacketVector n) : ℝ≥0∞ := ∫⁻ t, ‖f t‖ₑ ^ 2

theorem vectorEnergy_eq_sum {f : ℝ → PacketVector n} (hf : MemLp f 2 volume) :
    vectorEnergy f = ∑ i, energy (fun t => f t i) := by
  have hpt (t : ℝ) : ‖f t‖ₑ ^ 2 = ∑ i, ‖f t i‖ₑ ^ 2 := by
    simp_rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
      EuclideanSpace.norm_sq_eq, ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
  simp only [vectorEnergy, energy, hpt]
  exact lintegral_finsetSum' _ (fun i _ => (hf.eval_piLp i).1.enorm.pow_const 2)

theorem Schedule.vectorOutput_memLp {C : ℝ} (S : Schedule h d) (hg : IsGain S C)
    {f : ℝ → PacketVector n} (hf : MemLp f 2 volume) : MemLp (S.vectorOutput f) 2 volume := by
  apply MemLp.of_eval_piLp
  intro i
  simpa only [S.vectorOutput_apply hf] using S.output_memLp hg (hf.eval_piLp i)

def IsVectorGain (n : ℕ) (S : Schedule h d) (C : ℝ) : Prop :=
  0 ≤ C ∧ ∀ f : ℝ → PacketVector n, MemLp f 2 volume →
    vectorEnergy (S.vectorOutput f) ≤ ENNReal.ofReal C ^ 2 * vectorEnergy f

/-- Equivalent gain predicates on physical inputs, without any choice of L² representatives. -/
theorem isVectorGain_iff (hn : n ≠ 0) (S : Schedule h d) (C : ℝ) :
    IsVectorGain n S C ↔ IsGain S C := by
  constructor
  · rintro ⟨hC, hbound⟩
    refine ⟨hC, fun f hf => ?_⟩
    let i : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
    let axis (g : ℝ → ℝ) (t : ℝ) : PacketVector n := EuclideanSpace.single i (g t)
    have hm : MemLp (axis f) 2 volume := by
      apply MemLp.of_eval_piLp
      intro j
      by_cases hj : j = i
      · simpa [axis, hj] using hf
      · simp [axis, hj]
    have he : S.vectorOutput (axis f) = axis (S.output f) := by
      funext t
      ext1 j
      rw [S.vectorOutput_apply hm]
      by_cases hj : j = i <;> simp [axis, PiLp.single_apply, hj, Schedule.output]
    have e (g : ℝ → ℝ) : vectorEnergy (axis g) = energy g := by
      simp [axis, vectorEnergy, energy, ← ofReal_norm]
    simpa only [he, e] using hbound (axis f) hm
  · intro hg
    refine ⟨hg.1, fun f hf => ?_⟩
    rw [vectorEnergy_eq_sum (S.vectorOutput_memLp hg hf), vectorEnergy_eq_sum hf, Finset.mul_sum]
    simp only [S.vectorOutput_apply hf]
    exact Finset.sum_le_sum fun i _ => hg.2 _ (hf.eval_piLp i)

/-- The same norm characterizes the physical Bochner-window energy inequality. -/
theorem norm_vectorLink_le_iff (hn : n ≠ 0) (hh : 0 < h) (hd : 0 ≤ d)
    (S : Schedule h d) {C : ℝ} (hC : 0 ≤ C) :
    ‖vectorLink n hh hd S‖ ≤ C ↔ IsVectorGain n S C := by
  rw [norm_vectorLink hn, isVectorGain_iff hn]
  exact S.norm_toOperator_le_iff _ hC

/-- The class maximum on actual vector operator norms, attained by the uniform schedule. -/
theorem vector_class_maximum (hn : n ≠ 0) {z : ℝ} (hh : 0 < h) (hd : 0 ≤ d)
    (hz : IsSharpRoot h d z) (A : Set (Schedule h d)) (hU : uniform h d hh hd ∈ A) :
    IsGreatest ((fun S => ‖vectorLink n hh hd S‖) '' A) (h/(2*z)) := by
  simpa only [norm_vectorLink hn] using class_maximum hh hd hz A hU

/-- Unweighted Euclidean form of the scalar phase-one theorem on the original timing class. -/
theorem vector_phase_one (hn : n ≠ 0) {l δ H : ℝ} (hl : 0 < l) (hlh : l ≤ h)
    (hδ : 0 ≤ δ) (hδd : δ ≤ d) (hH : h+d ≤ H) :
    let hh := hl.trans_le hlh
    let hd := hδ.trans hδd
    ∃! z : ℝ, IsSharpRoot h d z ∧
      sSup ((fun S => ‖vectorLink n hh hd S‖) '' {S : Schedule h d | Original l δ H S}) =
        ‖vectorLink n hh hd (uniform h d hh hd)‖ ∧
      ‖vectorLink n hh hd (uniform h d hh hd)‖ = h/(2*z) := by
  simpa only [norm_vectorLink hn] using phase_one hl hlh hδ hδd hH

end JFI
