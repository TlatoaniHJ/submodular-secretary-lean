import Secretary.StopProbLocal

/-! The expected number of opportunities from a prefix and purchase
list is the same for each remaining label. -/
open Finset SubmodularSecretary MeasureTheory
namespace Secretary.RankStop
noncomputable section
open Profiles
variable {n k : ℕ}
open Calendar (visible)
open Residual (birthLaw unitBirth)


variable (p : Plan k) (f : Objective n) (S : Items n) (r : Purchases n) (x : Fin n)


theorem roomAt_split (hx : x ∉ S) (l : List Stop) {t : ℝ}
    (hl : ∀ e ∈ l, e.time ≤ t) (b : Fin n → ℝ) :
    (if visible b t = S then weightAt f (visible b) l [] r else 0) =
      roomAt f S r x l t b - (if b x ≤ t then roomAt f S r x l t b else 0) := by
  by_cases hb : b x ≤ t
  · have hne : visible b t ≠ S :=
      fun he => hx (he ▸ (Calendar.mem_visible b t x).mpr hb)
    simp [hb,hne]
  have hn (y : ℝ) (hy : y ≤ t) : x ∉ visible b y :=
    fun h => hb (((Calendar.mem_visible b y x).mp h).trans hy)
  have hw : weightAt f (visible (absent x b)) l [] r = weightAt f (visible b) l [] r := by
    apply weightAt_visible
    intro e he
    rw [absent_visible x b e.hi,erase_eq_of_notMem (hn _ (hl e he))]
  simp [roomAt,hb,hw]

theorem roomAt_independent (hx : x ∉ S) (l : List Stop) {t : ℝ}
    (ht : t ∈ Set.Icc (0:ℝ) 1) (hl : ∀ e ∈ l, e.time ≤ t) :
    (∫ b, if visible b t = S then weightAt f (visible b) l [] r else 0 ∂birthLaw n) =
      (1-t) * ∫ b, roomAt f S r x l t b ∂birthLaw n := by
  have hi : Integrable (roomAt f S r x l t) (birthLaw n) :=
    integral_bounded (roomAt_meas _ _ _ _ measurable_const measurable_const measurable_id)
      (roomAt_bounds _ _ _ _ _ _)
  have hu : Integrable (fun b => if b x ≤ t then roomAt f S r x l t b else 0) (birthLaw n) :=
    hi.indicator (measurableSet_le (measurable_pi_apply _) measurable_const)
  simp only [roomAt_split f S r x hx l hl]
  rw [integral_sub hi hu,Residual.separate x _ t ht (roomAt_update f S r x l t),sub_mul,one_mul]

theorem arrivals_equal {y : Fin n} (hx : x ∉ S) (hy : y ∉ S) :
    arrivals p f S r x = arrivals p f S r y := by
  rw [arrivals,arrivals,trial_integral p (supply_int p f S r x),
    trial_integral p (supply_int p f S r y)]
  apply integral_congr_ae
  have ht : ∀ᵐ t ∂unitBirth, t ∈ Set.Ico (0:ℝ) 1 := by
    rw [unitBirth,Measure.restrict_congr_set Ico_ae_eq_Icc.symm]
    exact ae_restrict_mem measurableSet_Ico
  filter_upwards [ht] with t ht
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun w => ?_
  have hi : t ∈ Set.Icc (0:ℝ) 1 := ⟨ht.1,ht.2.le⟩
  have hl := fun e he => (pathAt_times p t w e he).2
  apply mul_left_cancel₀ (sub_pos.mpr ht.2).ne'
  exact (roomAt_independent f S r x hx _ hi hl).symm.trans
    (roomAt_independent f S r y hy _ hi hl)

end
end Secretary.RankStop
