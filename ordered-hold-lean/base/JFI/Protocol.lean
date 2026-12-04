import JFI.Sharp

open Set Filter
noncomputable section
namespace JFI

/-- Every raw pair of sequences satisfying the original timing inequalities is represented.
    In particular, the cofinality field of `Schedule` does not shrink the timing class. -/
theorem of_original_times {l h δ d H : ℝ} (hl : 0 < l) (hδ : 0 ≤ δ)
    (s delay : ℕ → ℝ) (hs : 0 ≤ s 0)
    (gaps : ∀ k, s (k+1)-s k ∈ Icc l h) (delays : ∀ k, delay k ∈ Icc δ d)
    (ordered : Monotone (fun k => s k + delay k)) (start : s 0+delay 0 ∈ Icc (h+d) H) :
    ∃ S : Schedule h d, S.s = s ∧ S.a = (fun k => s k+delay k) ∧ Original l δ H S := by
  have bound (k : ℕ) : (k:ℝ)*l+s 0 ≤ s k := by
    induction k with
    | zero => simp
    | succ k ih => push_cast; nlinarith [(gaps k).1]
  have tend : Tendsto s atTop atTop := by
    apply tendsto_atTop_mono bound
    exact (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const hl |>.atTop_add tendsto_const_nhds
  let S : Schedule h d := {
    s := s, a := fun k => s k+delay k, s0 := hs,
    inc := strictMono_nat_of_lt_succ (fun k => by linarith [(gaps k).1]),
    gap := fun k => (gaps k).2, unbounded := tend,
    after := fun k => le_add_of_nonneg_right (hδ.trans (delays k).1),
    deadline := fun k => by linarith [(delays k).2], ordered := ordered }
  exact ⟨S,rfl,rfl,fun k => (gaps k).1,fun k => by dsimp [S]; linarith [(delays k).1],start.1,start.2⟩

/-- Ties are not thrown out. Exactly one nonempty holding interval contains every time
    at or after the first delivery: choose the predecessor of the first strictly later one. -/
theorem Schedule.holding_exists {h d : ℝ} (S : Schedule h d) {t : ℝ} (ht : S.a 0 ≤ t) :
    ∃! k : ℕ, t ∈ Ico (S.a k) (S.a (k+1)) := by
  classical
  obtain ⟨n, hn⟩ := (S.unbounded.eventually (eventually_gt_atTop t)).exists
  have ex : ∃ k : ℕ, t < S.a k := ⟨n, hn.trans_le (S.after n)⟩
  let p := Nat.find ex
  have hp : t < S.a p := Nat.find_spec ex
  have hp0 : p ≠ 0 := by intro e; rw [e] at hp; exact ht.not_gt hp
  have hpred : p-1 < p := by omega
  have hprev : S.a (p-1) ≤ t := not_lt.mp (Nat.find_min ex hpred)
  have hstep : p-1+1 = p := by omega
  refine ⟨p-1, ⟨hprev, hstep.symm ▸ hp⟩, ?_⟩
  rintro j ⟨hj,hj'⟩
  rcases lt_trichotomy j (p-1) with H|H|H
  · exact False.elim ((hj'.trans_le ((S.ordered (by omega : j+1 ≤ p-1)).trans hprev)).false)
  · exact H
  · exact False.elim ((hp.trans_le ((S.ordered (by omega : p ≤ j)).trans hj)).false)
end JFI
