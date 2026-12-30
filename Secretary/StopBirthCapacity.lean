import Secretary.StopCapacityMeas

/-! The expected demand for a purchase from a given history is at
most the expected mass of arrivals with that history. -/
open Finset SubmodularSecretary MeasureTheory
namespace Secretary.RankStop
noncomputable section
open Profiles
variable {n k : ℕ}
open Calendar (visible)
open Residual (birthLaw unitBirth)


variable (p : Plan k) (f : Objective n) (S : Items n) (r : Purchases n) (x : Fin n)


theorem live_unbought {A T : Items n} {ℓ : ℕ} (hx : x ∈ live f A T ℓ) : x ∉ A := by
  intro h
  have hz := (live_mem f A T ℓ x hx).2
  simp [profit,insert_eq_of_mem h] at hz

theorem buyAt_le (l : List Stop) (t : ℝ) (ht : 0 ≤ t) (b : Fin n → ℝ) :
    buyAt p f S r x l t b ≤ (if b x ≤ t then roomAt f S r x l t b else 0) / t := by
  have hc := cutoffTime_pos p
  unfold buyAt
  split
  next h =>
    obtain ⟨he,hs,hx⟩ := h
    have hxt := (Calendar.mem_visible _ _ _).mp (live_mem _ _ _ _ _ hx).1
    simp only [hxt,roomAt,hs,ite_true]
    apply div_le_div_of_nonneg_right _ (hc.trans he.1).le
    apply weightAt_delete f x
    · exact fun h => live_unbought f x hx (List.mem_toFinset.mpr h)
    · intro e _
      rw [absent_visible x b e.hi]
      exact erase_subset _ _
    · intro e _ i hi hn
      rw [absent_visible x b e.hi]
      exact mem_erase.mpr ⟨hn,hi⟩
  next =>
    apply div_nonneg _ ht
    split
    · exact (roomAt_bounds _ _ _ _ _ _ _).1
    · rfl

theorem birth_capacity (l : List Stop) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    (∫ b, buyAt p f S r x l t b ∂birthLaw n) ≤
      ∫ b, roomAt f S r x l t b ∂birthLaw n := by
  have hi : Integrable (roomAt f S r x l t) (birthLaw n) :=
    integral_bounded (roomAt_meas _ _ _ _ measurable_const measurable_const measurable_id)
      (roomAt_bounds _ _ _ _ _ _)
  have hj : Integrable (buyAt p f S r x l t) (birthLaw n) :=
    integral_bounded (buyAt_meas _ _ _ _ _ measurable_const measurable_const measurable_id)
      (buyAt_bounds _ _ _ _ _ _ _)
  have hu : Integrable (fun b => if b x ≤ t then roomAt f S r x l t b else 0) (birthLaw n) :=
    hi.indicator (measurableSet_le (measurable_pi_apply _) measurable_const)
  apply (integral_mono hj (hu.div_const t) (buyAt_le p f S r x l t ht.1)).trans
  rw [integral_div,Residual.separate x _ t ht (roomAt_update f S r x l t)]
  rcases ht.1.eq_or_lt with he|he
  · rw [← he,zero_mul,zero_div]
    exact integral_nonneg fun _ => (roomAt_bounds _ _ _ _ _ _ _).1
  · rw [mul_div_cancel_left₀ _ he.ne']

end
end Secretary.RankStop
