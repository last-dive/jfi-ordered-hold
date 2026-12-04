import Acceptance23
-- Deliberate failure: the positive definite two-coordinate metric is not diagonal.
example : JFID.CL.ClosedTests.R 0 0 1 = 0 := by
  with_reducible exact JFID.CL.ClosedTests.cross_weight
