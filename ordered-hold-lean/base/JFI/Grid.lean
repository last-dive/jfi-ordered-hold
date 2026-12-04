import JFI.Model

open Set MeasureTheory Filter
open scoped ENNReal Topology
noncomputable section
namespace JFI

namespace Grid
variable {h d γ : ℝ} (G : Grid h)

theorem le_cell_iff (k : ℤ) (x : ℝ) : k ≤ G.cell x ↔ G.node k ≤ x := by
  refine ⟨fun e => (G.strict.monotone e).trans (G.here x).1, fun e => ?_⟩
  by_contra! hn
  exact (not_lt_of_ge e) ((G.here x).2.trans_le (G.strict.monotone (by omega)))

theorem cell_le_iff (x : ℝ) (k : ℤ) : G.cell x ≤ k ↔ x < G.node (k+1) := by
  rw [← not_le, ← G.le_cell_iff]
  omega

theorem left_le_iff (x v : ℝ) : G.left x ≤ v ↔ x < G.right v :=
  (G.le_cell_iff (G.cell x) v).symm.trans (G.cell_le_iff x (G.cell v))

theorem cell_eq_iff (x : ℝ) (k : ℤ) : G.cell x = k ↔ x ∈ Ico (G.node k) (G.node (k+1)) := by
  change _ ↔ _ ≤ _ ∧ _ < _
  rw [← G.le_cell_iff, ← G.cell_le_iff]
  omega

theorem cell_node (k : ℤ) : G.cell (G.node k) = k :=
  (G.cell_eq_iff _ _).2 ⟨le_rfl, G.strict (by omega)⟩

theorem measurable_cell : Measurable G.cell := by
  apply measurable_to_countable
  intro y
  have e : G.cell ⁻¹' {G.cell y} = Ico (G.node (G.cell y)) (G.right y) := by
    ext x; exact G.cell_eq_iff x (G.cell y)
  rw [e]; exact measurableSet_Ico

theorem measurable_left : Measurable G.left :=
  (measurable_of_countable G.node).comp G.measurable_cell

theorem measurable_right : Measurable G.right :=
  (measurable_of_countable (fun i : ℤ => G.node (i+1))).comp G.measurable_cell

theorem left_dist_mem (x : ℝ) : x - G.left x ∈ Icc 0 h := by
  obtain ⟨ha,hb⟩ := G.here x
  change 0 ≤ x - G.node (G.cell x) ∧ x - G.node (G.cell x) ≤ h
  exact ⟨sub_nonneg.mpr ha, (sub_le_sub_right hb.le _).trans (G.step _)⟩

theorem right_dist_mem (v : ℝ) : G.right v - v ∈ Ioc 0 h := by
  obtain ⟨ha,hb⟩ := G.here v
  exact ⟨sub_pos.mpr hb, (sub_le_sub_left ha _).trans (G.step _)⟩

theorem measurable_oWeight_of_measurable {φ : ℝ → ℝ} (hm : Measurable φ) :
    Measurable (G.oWeight φ) := hm.comp (measurable_id.sub G.measurable_left)

theorem measurable_iWeight_of_measurable {φ : ℝ → ℝ} (hm : Measurable φ) :
    Measurable (G.iWeight φ) := hm.comp (G.measurable_right.sub measurable_id)

theorem measurable_oWeight {φ : ℝ → ℝ} (hp : ContinuousOn φ (Icc 0 h)) :
    Measurable (G.oWeight φ) := hp.domRestrict.measurable.comp
      ((measurable_id.sub G.measurable_left).subtype_mk (h := G.left_dist_mem))

theorem measurable_iWeight {φ : ℝ → ℝ} (hp : ContinuousOn φ (Icc 0 h)) :
    Measurable (G.iWeight φ) := hp.domRestrict.measurable.comp
      ((G.measurable_right.sub measurable_id).subtype_mk
        (h := fun v => Ioc_subset_Icc_self (G.right_dist_mem v)))

theorem left_lt_ae : ∀ᵐ x ∂volume, G.left x < x := by
  filter_upwards [(countable_range G.node).ae_notMem volume] with x hx
  exact lt_of_le_of_ne (G.here x).1 (fun e => hx ⟨_, e⟩)

theorem iWeight_pos (P : Profile h d γ) (v : ℝ) : 0 < G.iWeight P.φ v :=
  P.pos _ (G.right_dist_mem v)

theorem iWeight_pos_ae (P : Profile h d γ) : ∀ᵐ v ∂volume, 0 < G.iWeight P.φ v :=
  Eventually.of_forall (G.iWeight_pos P)

theorem oWeight_nonneg (P : Profile h d γ) (x : ℝ) : 0 ≤ G.oWeight P.φ x :=
  P.nonneg _ (G.left_dist_mem x)

theorem oWeight_pos_ae (P : Profile h d γ) : ∀ᵐ x ∂volume, 0 < G.oWeight P.φ x := by
  filter_upwards [G.left_lt_ae] with x hx
  exact P.pos _ ⟨sub_pos.mpr hx, (G.left_dist_mem x).2⟩
end Grid

namespace Schedule
variable {h d : ℝ} (S : Schedule h d)

/-- Place virtual nodes at a uniform spacing to the left of the first physical sample. -/
def extNode (i : ℤ) : ℝ := if 0 ≤ i then S.s i.toNat else S.s 0 + (i : ℝ) * h

@[simp] theorem extNode_nat (k : ℕ) : S.extNode (k : ℤ) = S.s k := by simp [extNode]

theorem extNode_of_nonpos {i : ℤ} (hi : i ≤ 0) : S.extNode i = S.s 0 + (i : ℝ) * h := by
  rcases lt_or_eq_of_le hi with hi | rfl
  · simp [extNode, not_le.mpr hi]
  · simp [extNode]

private theorem extNode_gap (hh : 0 < h) (i : ℤ) :
    S.extNode i < S.extNode (i+1) ∧ S.extNode (i+1) - S.extNode i ≤ h := by
  by_cases hi : 0 ≤ i
  · lift i to ℕ using hi with n
    rw [← Nat.cast_one (R := ℤ), ← Nat.cast_add, S.extNode_nat, S.extNode_nat]
    exact ⟨S.inc (Nat.lt_succ_self n), S.gap n⟩
  · rw [S.extNode_of_nonpos (show i ≤ 0 by omega), S.extNode_of_nonpos (show i+1 ≤ 0 by omega)]
    push_cast
    constructor <;> linarith

private theorem extNode_exists_cell (hh : 0 < h) (x : ℝ) :
    ∃ k : ℤ, S.extNode k ≤ x ∧ x < S.extNode (k+1) := by
  have hmono := strictMono_int_of_lt_succ fun i => (S.extNode_gap hh i).1
  obtain ⟨n, hn⟩ := (S.unbounded.eventually (eventually_gt_atTop x)).exists
  have hn' : x < S.extNode (n : ℤ) := by simpa using hn
  have hb : ∃ n : ℤ, ∀ i, S.extNode i ≤ x → i ≤ n :=
    ⟨n, fun _ hi => (hmono.lt_iff_lt.mp (hi.trans_lt hn')).le⟩
  obtain ⟨i, hi⟩ := exists_int_lt (min 0 ((x-S.s 0)/h))
  have hi₀ : i ≤ 0 := by exact_mod_cast (hi.trans_le (min_le_left _ _)).le
  have hil := (lt_div_iff₀ hh).mp (hi.trans_le (min_le_right _ _))
  have he : S.extNode i ≤ x := by rw [S.extNode_of_nonpos hi₀]; linarith
  obtain ⟨k, hk, hmax⟩ := Int.exists_greatest_of_bdd hb ⟨i, he⟩
  refine ⟨k, hk, lt_of_not_ge fun e => ?_⟩
  have := hmax _ e
  omega

def extension (hh : 0 < h) : Grid h where
  node := S.extNode
  cell x := (S.extNode_exists_cell hh x).choose
  strict := strictMono_int_of_lt_succ fun i => (S.extNode_gap hh i).1
  step i := (S.extNode_gap hh i).2
  here x := (S.extNode_exists_cell hh x).choose_spec

@[simp] theorem ext_node_nat (hh : 0 < h) (k : ℕ) : (S.extension hh).node (k : ℤ) = S.s k :=
  S.extNode_nat k

theorem ext_node_nonpos (hh : 0 < h) {k : ℤ} (hk : k ≤ 0) :
    (S.extension hh).node k = S.s 0 + (k : ℝ)*h := S.extNode_of_nonpos hk

/-- A live packet at index `k` has not yet reached the next deadline cell: `t-d < s(k+1)`.
Thus the virtual left endpoint cannot exceed `s k`, even before the first physical sample. -/
theorem window_subset (hh : 0 < h) (t : ℝ) :
    S.window t ⊆ Ioc ((S.extension hh).left (t-d)) t := by
  rintro v ⟨k, _, ht, hv, hv'⟩
  have hu : t-d < S.s (k+1) := by linarith [S.deadline (k+1)]
  have hc : (S.extension hh).cell (t-d) ≤ (k : ℤ) := by
    apply ((S.extension hh).cell_le_iff _ _).2
    simpa only [← Nat.cast_one (R := ℤ), ← Nat.cast_add, S.ext_node_nat] using hu
  have hl := (S.extension hh).strict.monotone hc
  rw [S.ext_node_nat] at hl
  exact ⟨hl.trans_lt hv, hv'⟩
end Schedule

end JFI
