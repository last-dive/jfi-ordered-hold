import Acceptance22

open JFIC JFIWeighted

-- Deliberate negative control: turn the zero-delay pole equality into the
-- strict interior condition that is valid only for positive delay.
example :
    let p := ‖weightedHalfLink (h := 1) (d := 0) (α := 1) (by norm_num) (by norm_num) (by norm_num)
      (JFI.uniform 1 0 (by norm_num) (by norm_num))‖⁻¹
    1/2 < pole 1 p := by
  with_reducible exact CClient.unit_pole.2.1
