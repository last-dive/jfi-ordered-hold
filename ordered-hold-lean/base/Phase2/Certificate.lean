import Phase2.Model

noncomputable section
namespace JFI180

theorem storage_lower (x : State) : x.1^2 + x.2^2 ≤ storage x := by
  unfold storage
  nlinarith only [sq_nonneg (x.1+x.2), sq_nonneg x.1]

theorem storage_upper (x : State) : storage x ≤ 40*(x.1^2+x.2^2) := by
  unfold storage
  nlinarith only [sq_nonneg (x.1-x.2), sq_nonneg x.1, sq_nonneg x.2]

/-- Exact completion of squares, eliminating v₁, v₂, x₁, x₂ in order.
The reserved diagonal margin is 1/1000 in each of the four coordinates. -/
private theorem cert_gap (x v : State) :
    let y := closedY x v
    dstore x (rate • x + y) + 18*(g1^2*y.1^2-v.1^2) + 72*(g2^2*y.2^2-v.2^2)
      ≤ -(x.1^2+x.2^2+v.1^2+v.2^2)/1000 := by
  apply sub_nonneg.mp
  calc
    0 ≤ (72571/5000 : ℝ)*(v.1 + (97728*x.1-2424*x.2)/72571)^2
        + (2829619/125000)*(v.2 + (5480808*x.1+1495184*x.2)/2829619)^2
        + (94108468465237/41069656089800)*(x.1 + 562945566330253*x.2/2352711711630925)^2
        + (33585062132754617/5881779279077312500)*x.2^2 := by positivity
    _ = _ := by
      dsimp [dstore, closedY, rate, g1, g2]
      ring

theorem cert_diss (x v : State) :
    let y := closedY x v
    dstore x (rate • x + y) + 18*(g1^2*y.1^2-v.1^2) + 72*(g2^2*y.2^2-v.2^2) ≤ 0 := by
  apply (cert_gap x v).trans
  apply div_nonpos_of_nonpos_of_nonneg <;> first | exact neg_nonpos.mpr (by positivity) | norm_num

theorem staticCert_g : StaticCert g1 g2 := by
  refine ⟨30, 3, 4, 18, 72, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  intro x v h
  have hsum : 0 < x.1^2+x.2^2+v.1^2+v.2^2 := by
    by_contra! hz
    have hzero (a b c d : ℝ) (hn : a^2+b^2+c^2+d^2 ≤ 0) : a = 0 := by
      by_contra ha
      nlinarith only [hn, sq_pos_of_ne_zero ha, sq_nonneg b, sq_nonneg c, sq_nonneg d]
    rcases h with hx | hv
    · apply hx; apply Prod.ext
      · exact hzero _ _ _ _ hz
      · exact hzero x.2 x.1 v.1 v.2 (by linarith only [hz])
    · apply hv; apply Prod.ext
      · exact hzero v.1 x.1 x.2 v.2 (by linarith only [hz])
      · exact hzero v.2 x.1 x.2 v.1 (by linarith only [hz])
  have hl : 0 ≤ storage x := le_trans (by positivity) (storage_lower x)
  have hg := cert_gap x v
  let y := closedY x v
  calc
    oldQ 30 3 4 18 72 g1 g2 x v =
        dstore x (rate • x + y) + 18*(g1^2*y.1^2-v.1^2) + 72*(g2^2*y.2^2-v.2^2)
          - 2*rate*storage x := by dsimp [y, oldQ, dstore, storage, rate]; ring
    _ ≤ -(x.1^2+x.2^2+v.1^2+v.2^2)/1000 :=
      (sub_le_self _ (mul_nonneg (by norm_num [rate]) hl)).trans hg
    _ < 0 := div_neg_of_neg_of_pos (neg_neg_of_pos hsum) (by norm_num)

theorem staticCert_mono {a b A B : ℝ} (hc : StaticCert A B) (ha : a^2 ≤ A^2)
    (hb : b^2 ≤ B^2) : StaticCert a b := by
  obtain ⟨p,q,k,r,s,hp,hk,hr,hs,hh⟩ := hc
  refine ⟨p,q,k,r,s,hp,hk,hr,hs,?_⟩
  intro x v hv
  apply lt_of_le_of_lt _ (hh x v hv)
  dsimp only [oldQ]
  gcongr

end JFI180
