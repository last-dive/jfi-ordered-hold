import Phase2.Model
import Mathlib.Analysis.Real.Pi.Bounds

namespace JFI180

/-- The two outputs are `-3 • xI` and `3 • xR`, respectively. Adding
    the quadratic forms thus eliminates the entire symmetric storage term. -/
private lemma test_sum (p q b r s G K : ℝ) :
    oldQ p q b r s G K (1, -7/4) (-5/4, -103/92) +
    oldQ p q b r s G K (0, -3) (0, 141/92) =
    r * (9*G^2 - 25/16) + s * ((81 + 441/16)*K^2 - (103^2 + 141^2)/92^2) := by
  unfold oldQ closedY
  dsimp only
  ring

/-- No strict static certificate in the specified class exists for the split gains.
    This excludes a certificate class, not stability of the plant. -/
theorem split_impossible : ¬StaticCert (split h1 d) (split h2 d) := by
  rintro ⟨p, q, b, r, s, _, _, hr, hs, hneg⟩
  have hR := hneg (1, -7/4) (-5/4, -103/92) (Or.inl (by
    intro h; have := congrArg Prod.fst h; norm_num at this))
  have hI := hneg (0, -3) (0, 141/92) (Or.inl (by
    intro h; have := congrArg Prod.snd h; norm_num at this))
  have hsum := add_neg hR hI
  rw [test_sum] at hsum
  have hG : (0.4569 : ℝ) < split h1 d := by
    unfold split
    rw [← sub_lt_iff_lt_add', lt_div_iff₀ Real.pi_pos]
    linarith only [Real.pi_lt_d4]
  have hK : (0.1895 : ℝ) < split h2 d := by
    unfold split
    rw [← sub_lt_iff_lt_add', lt_div_iff₀ Real.pi_pos]
    linarith only [Real.pi_lt_d4]
  have h₁ : 0 < 9*(split h1 d)^2 - 25/16 := by
    nlinarith only [hG, sq_nonneg (split h1 d - 0.4569)]
  have h₂ : 0 < (81 + 441/16)*(split h2 d)^2 - (103^2 + 141^2)/92^2 := by
    nlinarith only [hK, sq_nonneg (split h2 d - 0.1895)]
  exact (not_lt_of_ge (add_pos (mul_pos hr h₁) (mul_pos hs h₂)).le) hsum

end JFI180
