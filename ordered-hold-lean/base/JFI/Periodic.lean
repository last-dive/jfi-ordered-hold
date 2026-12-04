import JFI.Model
import Probe

open Set MeasureTheory Filter
noncomputable section
namespace JFI

variable {h : ℝ} {φ : ℝ → ℝ}

theorem phase_periodic (hh : 0 < h) : Function.Periodic (phase h) h := by
  intro t
  simp only [phase, add_div, div_self hh.ne', Int.floor_add_one, Int.cast_add, Int.cast_one]
  ring

theorem per_periodic (hh : 0 < h) : Function.Periodic (per h φ) h := by
  intro t
  simp only [per, phase_periodic hh t]

theorem phase_mem (hh : 0 < h) (t : ℝ) : phase h t ∈ Ico 0 h := by
  constructor
  · exact sub_nonneg.mpr ((le_div_iff₀ hh).mp (Int.floor_le _))
  · have H := (div_lt_iff₀ hh).mp (Int.lt_floor_add_one (t/h))
    unfold phase
    linarith only [H, show ((⌊t/h⌋:ℤ)+1:ℝ)*h = (⌊t/h⌋:ℤ)*h+h by ring]

theorem phase_of_mem_Ico (hh : 0 < h) {t : ℝ} (ht : t ∈ Ico 0 h) : phase h t = t := by
  have H : ⌊t/h⌋ = 0 := Int.floor_eq_zero_iff.mpr
    ⟨div_nonneg ht.1 hh.le, (div_lt_one hh).mpr ht.2⟩
  simp [phase, H]

theorem prim_eq_template (hh : 0 < h) {x : ℝ} (hx : x ∈ Icc 0 h) :
    prim h φ x = ∫ t in 0..x, φ (h-t) := by
  apply intervalIntegral.integral_congr_Ioo_of_le hx.1
  intro t ht
  rw [per, phase_of_mem_Ico hh ⟨ht.1.le, ht.2.trans_le hx.2⟩]

theorem prim_short (hh : 0 < h) {x : ℝ} (hx : x ∈ Icc 0 h) :
    prim h φ x = ∫ t in h-x..h, φ t := by
  rw [prim_eq_template hh hx, intervalIntegral.integral_comp_sub_left, sub_zero]

private theorem per_integrable_of_template (hh : 0 < h)
    (hi : IntervalIntegrable (fun t => φ (h-t)) volume 0 h) (a b : ℝ) :
    IntervalIntegrable (per h φ) volume a b := by
  apply (per_periodic hh).intervalIntegrable₀ hh.ne' _ a b
  refine (intervalIntegrable_congr_uIoo ?_).mpr hi
  rw [uIoo_of_le hh.le]
  intro t ht
  rw [per, phase_of_mem_Ico hh ⟨ht.1.le, ht.2⟩]

theorem per_intervalIntegrable (hh : 0 < h) (hc : ContinuousOn φ (Icc 0 h)) (a b : ℝ) :
    IntervalIntegrable (per h φ) volume a b := by
  apply per_integrable_of_template hh _ a b
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hh.le]
  apply hc.comp (continuous_const.sub continuous_id).continuousOn
  intro t ht
  exact ⟨sub_nonneg.mpr ht.2, sub_le_self h ht.1⟩

private theorem prim_add_period' (hh : 0 < h)
    (hi : ∀ a b, IntervalIntegrable (per h φ) volume a b) (x : ℝ) :
    prim h φ (x+h) = prim h φ x + prim h φ h := by
  simpa only [prim, zero_add] using (per_periodic hh).intervalIntegral_add_eq_add 0 x hi

theorem prim_add_period (hh : 0 < h) (hc : ContinuousOn φ (Icc 0 h)) (x : ℝ) :
    prim h φ (x+h) = prim h φ x + prim h φ h :=
  prim_add_period' hh (per_intervalIntegrable hh hc) x

private theorem prim_nat_shift' (hh : 0 < h)
    (hi : ∀ a b, IntervalIntegrable (per h φ) volume a b) (n : ℕ) (x : ℝ) :
    prim h φ ((n:ℝ)*h+x) = (n:ℝ)*prim h φ h + prim h φ x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, show ((n:ℝ)+1)*h+x = ((n:ℝ)*h+x)+h by ring,
      prim_add_period' hh hi, ih]
    ring

theorem prim_nat_shift (hh : 0 < h) (hc : ContinuousOn φ (Icc 0 h)) (n : ℕ) (x : ℝ) :
    prim h φ ((n:ℝ)*h+x) = (n:ℝ)*prim h φ h + prim h φ x :=
  prim_nat_shift' hh (per_intervalIntegrable hh hc) n x

theorem prim_nat_add (hh : 0 < h) (hc : ContinuousOn φ (Icc 0 h)) (n : ℕ) {x : ℝ}
    (hx : x ∈ Icc 0 h) : prim h φ ((n:ℝ)*h+x) =
      (n:ℝ)*(∫ t in 0..h, φ t) + ∫ t in h-x..h, φ t := by
  rw [prim_nat_shift hh hc, prim_short hh (show h ∈ Icc 0 h from ⟨hh.le, le_rfl⟩),
    sub_self, prim_short hh hx]

def CellData.toProfile {h b d γ : ℝ} {m : ℕ} (C : CellData h b γ m) (hh : 0 < h)
    (hb : b ∈ Icc 0 h) (hd : d = (m:ℝ)*h+b) : Profile h d γ where
  φ := C.φ
  cont := C.cont
  mono := C.mono
  nonneg := C.nonneg
  pos := C.pos
  eqn := by
    intro x hx
    by_cases hcase : x ≤ h-b
    · rw [hd, add_assoc, prim_nat_add hh C.cont m
        (show b+x ∈ Icc 0 h from ⟨add_nonneg hb.1 hx.1, by linarith⟩),
        C.leftEq x ⟨hx.1, hcase⟩, sub_add_eq_sub_sub]
    · have hrem : b+x-h ∈ Icc 0 h := ⟨by linarith, by linarith [hb.2, hx.2]⟩
      rw [hd, show (m:ℝ)*h+b+x = ((m+1:ℕ):ℝ)*h+(b+x-h) by push_cast; ring,
        prim_nat_add hh C.cont _ hrem, Nat.cast_add_one, C.rightEq x ⟨by linarith, hx.2⟩,
        show h-(b+x-h) = 2*h-b-x by ring]

/-- Even without continuity, the integral of the last `w` of the reflected cell is a
lower bound for the increment of the primitive over any arc of length `w`. -/
theorem tail_incr_of_monotoneOn (hh : 0 < h) (hm : MonotoneOn φ (Icc 0 h))
    {L w : ℝ} (hL : 0 ≤ L) (hw : w ∈ Icc 0 h) :
    (∫ t in 0..w, φ t) + prim h φ L ≤ prim h φ (L+w) := by
  let n : ℕ := ⌊L/h⌋₊
  let s : ℝ := L-(n:ℝ)*h
  have hs : s ∈ Icc 0 h := by
    constructor
    · exact sub_nonneg.mpr ((le_div_iff₀ hh).mp (Nat.floor_le (div_nonneg hL hh.le)))
    · have H : L < ((n:ℝ)+1)*h := (div_lt_iff₀ hh).mp (Nat.lt_floor_add_one _)
      dsimp only [s]
      linarith only [H, show ((n:ℝ)+1)*h = (n:ℝ)*h+h by ring]
  have hrep : (n:ℝ)*h+s = L := by dsimp only [s]; ring
  let F := fun t => φ (h-t)
  have mem {t : ℝ} (ht : t ∈ Icc 0 h) : h-t ∈ Icc 0 h :=
    ⟨sub_nonneg.mpr ht.2, sub_le_self h ht.1⟩
  have anti : AntitoneOn F (Icc 0 h) := fun _ ht _ hu htu => hm (mem hu) (mem ht) (by linarith)
  have integ {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ h) :
      IntervalIntegrable F volume a b := by
    apply AntitoneOn.intervalIntegrable
    rw [uIcc_of_le hab]
    exact anti.mono (Icc_subset_Icc ha hb)
  have hi := per_integrable_of_template hh (φ := φ) (integ le_rfl hh.le le_rfl)
  rw [← hrep, add_assoc, prim_nat_shift' hh hi, prim_nat_shift' hh hi]
  suffices h : (∫ t in 0..w, φ t) + prim h φ s ≤ prim h φ (s+w) by linarith
  have cmp := JFIProbe.tail_le_arc anti hw.1 hw.2 hs.1 hs.2
  have href : (∫ t in h-w..h, F t) = ∫ t in 0..w, φ t := by
    simp only [F, intervalIntegral.integral_comp_sub_left, sub_self, sub_sub_cancel]
  rw [href] at cmp
  rw [prim_eq_template hh hs]
  by_cases hcase : s+w ≤ h
  · rw [if_pos hcase] at cmp
    rw [prim_eq_template hh ⟨add_nonneg hs.1 hw.1, hcase⟩]
    have adj := intervalIntegral.integral_add_adjacent_intervals (integ le_rfl hs.1 hs.2)
      (integ hs.1 (le_add_of_nonneg_right hw.1) hcase)
    change (∫ t in 0..w, φ t) + (∫ t in 0..s, F t) ≤ ∫ t in 0..s+w, F t
    linarith
  · rw [if_neg hcase] at cmp
    have hr : s+w-h ∈ Icc 0 h := ⟨by linarith, by linarith [hs.2, hw.2]⟩
    have step := prim_add_period' hh hi (s+w-h)
    rw [sub_add_cancel, prim_eq_template hh hr, prim_eq_template hh ⟨hh.le, le_rfl⟩] at step
    rw [step]
    change (∫ t in 0..w, φ t) + (∫ t in 0..s, F t) ≤
      (∫ t in 0..s+w-h, F t) + ∫ t in 0..h, F t
    have adj := intervalIntegral.integral_add_adjacent_intervals (integ le_rfl hs.1 hs.2)
      (integ hs.1 hs.2 le_rfl)
    linarith

theorem tail_incr (hh : 0 < h) (_hc : ContinuousOn φ (Icc 0 h)) (hm : MonotoneOn φ (Icc 0 h))
    {L w : ℝ} (hL : 0 ≤ L) (hw : w ∈ Icc 0 h) :
    (∫ t in 0..w, φ t) + prim h φ L ≤ prim h φ (L+w) := tail_incr_of_monotoneOn hh hm hL hw

end JFI
