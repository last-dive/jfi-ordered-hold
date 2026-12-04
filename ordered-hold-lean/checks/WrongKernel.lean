import Acceptance23
-- Deliberate failure: discard the j=1 term where the floor is exactly one.
example : JFID.kernel 1 0 0 (1/2) (1/2) = 0 := by
  with_reducible exact JFID.ProofTests.kernel_jump.2.1
