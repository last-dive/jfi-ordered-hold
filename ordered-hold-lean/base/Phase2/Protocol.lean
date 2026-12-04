import Phase2.Model

open Set MeasureTheory Filter
noncomputable section
namespace JFI180

/-- Independent original source and packet-delay sequences. A specified nonzero
    lower delay can be retained; proving for the larger [0,d] also covers that case. -/
structure Raw (h : ℝ) where
  s : ℕ → ℝ
  delay : ℕ → ℝ
  s0 : 0 ≤ s 0
  l : ℝ
  lpos : 0 < l
  gaps : ∀ k, s (k+1)-s k ∈ Icc l h
  delays : ∀ k, delay k ∈ Icc 0 d
  ordered : Monotone (fun k => s k + delay k)
  start : s 0+delay 0 ∈ Icc (h+d) H

theorem represents_raw (r1 : Raw h1) (r2 : Raw h2) : ∃ S : Timing, S.Legal ∧
    S.one.s=r1.s ∧ S.one.a=(fun k => r1.s k+r1.delay k) ∧
    S.two.s=r2.s ∧ S.two.a=(fun k => r2.s k+r2.delay k) := by
  obtain ⟨s1,hs1,ha1,hc1⟩ := JFI.of_original_times r1.lpos le_rfl r1.s r1.delay r1.s0 r1.gaps r1.delays r1.ordered r1.start
  obtain ⟨s2,hs2,ha2,hc2⟩ := JFI.of_original_times r2.lpos le_rfl r2.s r2.delay r2.s0 r2.gaps r2.delays r2.ordered r2.start
  exact ⟨⟨s1,s2⟩,⟨⟨r1.l,r1.lpos,hc1⟩,r2.l,r2.lpos,hc2⟩,hs1,ha1,hs2,ha2⟩

/-- A legal non-synchronous example at this very test point, with four coincident
    deliveries on the slow channel. There is no requirement d_k ≤ s_(k+1)-s_k. -/
def slowTies : JFI.Schedule h1 d where
  s k := 3/5 + (k:ℝ)/40
  a k := max (27/40) (3/5 + (k:ℝ)/40)
  s0 := by norm_num
  inc := by
    intro i j hij
    have h : (i:ℝ)<(j:ℝ) := by exact_mod_cast hij
    dsimp; linarith
  gap := by intro k; push_cast; linarith
  unbounded := by
    have h0 := (tendsto_natCast_atTop_atTop (R:=ℝ)).atTop_mul_const (by norm_num : (0:ℝ)<1/40)
    simpa only [mul_one_div,add_comm (3/5:ℝ)] using h0.atTop_add (tendsto_const_nhds (x := (3/5:ℝ)))
  after := fun _ => le_max_right _ _
  deadline := by intro k; apply max_le <;> linarith [Nat.cast_nonneg (α:=ℝ) k]
  ordered := by
    intro i j hij
    have h : (i:ℝ)≤(j:ℝ) := by exact_mod_cast hij
    apply max_le_max le_rfl; linarith

def asynchronousTest : Timing := ⟨slowTies, JFI.uniform h2 d (by norm_num) (by norm_num)⟩

theorem asynchronous_legal : asynchronousTest.Legal := by
  constructor
  · refine ⟨1/40,by norm_num,?_,?_,?_,?_⟩
    · intro k; dsimp [asynchronousTest, slowTies]; push_cast; linarith
    · intro k; exact sub_nonneg.mpr (slowTies.after k)
    · norm_num [asynchronousTest,slowTies]
    · norm_num [asynchronousTest,slowTies]
  · exact ⟨h2,by norm_num,JFI.uniform_original (by norm_num) (by norm_num) le_rfl (by norm_num) (by norm_num)⟩

theorem asynchronous_ties : asynchronousTest.one.a 0 = asynchronousTest.one.a 3 ∧
    asynchronousTest.one.s 1 < asynchronousTest.one.a 0 ∧ asynchronousTest.two.a 0 < asynchronousTest.one.a 0 := by
  norm_num [asynchronousTest,slowTies,JFI.uniform]

end JFI180
