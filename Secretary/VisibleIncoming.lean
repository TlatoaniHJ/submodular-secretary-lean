import Secretary.HistoryPayoff

/-! The online update on a history uses only the visible births, including at replay times. -/
open MeasureTheory ProbabilityTheory Finset SubmodularSecretary
namespace Secretary.Master.History
open Calendar Payments Coupling Residual Arrival
noncomputable section
variable {n : ℕ} (M : Constraint n) (f : Objective n) (b : Fin n → ℝ)

variable {t : ℝ} (e : Fin n)

theorem visible_stored (ht : t < 1) {s : ℝ} (hs : s ≤ t) :
    visible (stored t b) s = visible b s := by
  ext i
  simp only [mem_visible,stored]
  split
  · rfl
  · constructor <;> intro <;> linarith

theorem stored_twice (t : ℝ) : stored t (stored t b) = stored t b := by
  ext i
  simp only [stored]
  split <;> simp_all

theorem compatible_stored (ht : t < 1) (β : ℝ) (A : Items n) (L : Log n)
    (hl : ∀ p ∈ L, p.1 ≤ t) :
    compatible M f (Function.update (stored t b) e β) A L ↔
      compatible M f (Function.update b e β) A L := by
  induction L generalizing A with
  | nil => rfl
  | cons p L ih =>
    obtain ⟨s,i⟩ := p
    have hv : visible (Function.update (stored t b) e β) s =
        visible (Function.update b e β) s := by
      have he := visible_stored b ht (s := s) (hl (s,i) (by simp))
      ext j
      by_cases hj : j = e
      · simp [hj,mem_visible]
      · simpa only [mem_visible,Function.update_of_ne hj] using
          (show j ∈ visible (stored t b) s ↔ j ∈ visible b s by rw [he])
    simp only [compatible,hv,ih _ (fun p h => hl p (List.mem_cons_of_mem _ h))]

theorem incoming_stored (ht : t < 1) (X : StateTest n) (L : Log n)
    (hl : ∀ p ∈ L, p.1 ≤ t) :
    incoming M f (stored t b) e t X L = incoming M f b e t X L := by
  have hv := visible_stored b ht le_rfl
  have hc : Calendar.span M (stored t b) e t = Calendar.span M b e t := by
    unfold Calendar.span
    rw [hv]
    exact sigma_ext M _ (fun i hi => ite_eq_left ((mem_visible _ _ _).mp hi))
  unfold incoming transition
  have hg : offered (stored t b) e t X = offered b e t X := by
    funext β K
    simp only [offered,stored_twice]
  have hr : move e t X (stored t b) = move e t X b := by
    funext K
    simp only [move,stored_twice]
  rw [hg,hr]
  congr 1
  apply intervalIntegral.integral_congr
  intro u _
  dsimp only
  unfold success chance
  rw [hc]
  congr 1
  have hq := compatible_stored M f b e ht (t*u) ∅ L hl
  have hd : currentNominee M (visible (stored t b) t) (bought L) e f ↔
      currentNominee M (visible b t) (bought L) e f := by rw [hv]
  unfold replayed nominee
  split_ifs <;> first | rfl | tauto

theorem mean_incoming_stored (ht : t < 1) (X : StateTest n) :
    mean M f b (incoming M f (stored t b) e t X) t = mean M f b (incoming M f b e t X) t := by
  apply integral_congr_ae
  filter_upwards with m
  apply integral_congr_ae
  filter_upwards with u
  unfold avg total
  congr 1
  apply sum_congr rfl
  intro w _
  apply incoming_stored M f b e ht
  intro p hp
  have h := times_sublist M f (visible b) (rings (schedule u) t) ∅ w
  exact of_decide_eq_true (List.mem_filter.mp (h.subset (List.mem_map.mpr ⟨p,hp,rfl⟩))).2

end
end Secretary.Master.History
