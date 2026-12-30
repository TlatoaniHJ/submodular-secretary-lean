import Secretary.RingArrivalChange

/-! The mean purchase correction on an actual prefix, integrating out
the two unused decision draws for the arriving element. -/
open Set MeasureTheory ProbabilityTheory
open scoped NNReal
namespace Secretary.General.Forecast.Rings
open Combination Enclosure.Program
noncomputable section

open SubmodularSecretary
open scoped Classical ENNReal
variable {n : ℕ}
open Finset
variable (M : Constraint n) (f : Objective n)

open Master.History (StateTest Observes)
variable (xs : List (Fin n)) (e : Fin n)

def actualChange (X : StateTest n) (d : Draws n) :=
  if start < prefixTime M f d xs then
    X (projectBirths (insert e xs.toFinset) (cacheAfter M f d (xs ++ [e])).birth)
        (programLog M f d (xs ++ [e])) -
      X (projectBirths (insert e xs.toFinset)
        (Function.update (prefixBirth M f d xs e) e (prefixTime M f d xs)))
        (programLog M f d xs)
  else 0

theorem cacheBirth_meas :
    Measurable (fun d => (cacheAfter M f d xs).birth) := by
  apply Measurable.of_eval
  intro i
  exact run_measurable M f xs (fun m _ _ => m.birth i) (fun _ _ _ h => h.core.birth i)

theorem actualChange_int {B : ℝ} {X : StateTest n} (h : Observes B X) :
    Integrable (actualChange M f xs e X) (draws n) := by
  let := draws_probability n
  apply Master.bounded (B:=B+B)
  · have h₁ := programLog_meas M f (xs ++ [e])
      (fun d => X (projectBirths (insert e xs.toFinset) (cacheAfter M f d (xs ++ [e])).birth))
      (fun _ hl => h.1 ((project_meas _).comp (cacheBirth_meas M f (xs ++ [e]))) hl)
    have h₂ := programLog_meas M f xs
      (fun d => X (projectBirths (insert e xs.toFinset)
        (Function.update (prefixBirth M f d xs e) e (prefixTime M f d xs))))
      (fun _ hl => h.1 ((project_meas _).comp
        (Master.History.update_meas (prefixBirth_meas M f xs e) e (prefixTime_meas M f xs))) hl)
    exact Measurable.ite (measurableSet_lt measurable_const (prefixTime_meas M f xs))
      (h₁.sub h₂) measurable_const
  intro d
  unfold actualChange
  split
  · exact (norm_sub_le _ _).trans (add_le_add (h.2 _ _) (h.2 _ _))
  · have hb := (norm_nonneg _).trans (h.2 0 [])
    rw [norm_zero]
    exact add_nonneg hb hb

variable {M f xs e}

theorem actualChange_redraw (hn : Nonnegative f) (hf : Submodular f)
    (hx : xs.Nodup) (he : e ∉ xs) (d : Draws n) (u v : ℝ) (X : StateTest n) :
    actualChange M f xs e X (redraw e u v d) =
      if start < prefixTime M f d xs then
        trialChange M f (cacheAfter M f d xs) xs.toFinset (outAfter M f d xs) e
          (prefixTime M f d xs) (prefixBirth M f d xs e) (programLog M f d xs)
          (fun c => X (projectBirths (insert e xs.toFinset) c)) u v
      else 0 := by
  obtain ⟨hm,ho,hl⟩ := redraw_prefix (M:=M) e u v hn hf d hx he
  have ht : prefixTime M f (redraw e u v d) xs = prefixTime M f d xs := by
    unfold prefixTime
    rw [hm]
    rfl
  have hb : prefixBirth M f (redraw e u v d) xs e = prefixBirth M f d xs e := by
    simp only [prefixBirth,hm,ho,ht,redraw_refresh]
    rfl
  rw [actualChange,ht,hb,hl]
  split
  next ht' =>
    rw [redraw_log hn hf d hx he,redraw_result hn hf d hx he ht']
    rfl
  · rfl

theorem actualChange_integral (hn : Nonnegative f) (hf : Submodular f) (d : Draws n)
    (hd : TapeBounded d) (hx : xs.Nodup) (he : e ∉ xs) (X : StateTest n) :
    (∫ u in (0:ℝ)..1, ∫ v in (0:ℝ)..1, actualChange M f xs e X (redraw e u v d)) =
      if start < prefixTime M f d xs then
        arrivalChange M (zeroed f) xs.toFinset
          (projectBirths xs.toFinset (prefixBirth M f d xs e)) (programLog M f d xs)
          e (prefixTime M f d xs) X else 0 := by
  simp only [actualChange_redraw hn hf hx he,arrivalChange_project]
  by_cases ht : start < prefixTime M f d xs
  case neg => simp [ht]
  simp only [ite_eq_left ht]
  let m := cacheAfter M f d xs
  let o := outAfter M f d xs
  let S := xs.toFinset
  let t := prefixTime M f d xs
  let b := prefixBirth M f d xs e
  have hlen : xs.length < n := by
    have h := (List.nodup_cons.mpr ⟨he,hx⟩).length_le_card
    rw [List.length_cons,Fintype.card_fin] at h
    exact h
  have hc := execution_head_mem d M hn hf hx hlen
  have ht' : t ∈ Icc start 1 := ⟨ht.le,(clock_bounded d hn hf hd hx hc).2⟩
  have hv := execution_visible d hn hf (fun i => (hd (i,.inr 1)).2) hx hc
  have hv' : m.purchases ⊆ General.visible S b t :=
    refreshed_visible M hv e (reply f m S o e)
  have he' : e ∉ S := fun h => he (List.mem_toFinset.mp h)
  obtain ⟨hseen,h⟩ := execution_sound M f hn hf d xs hx
  have hs := execution_stores M f hn hf d xs hx
  dsimp only at hs
  rw [hseen] at h hs
  exact trial_arrival b h hs hv' he' ht' X

theorem arrivalChange_mean (hn : Nonnegative f) (hf : Submodular f)
    (hx : xs.Nodup) (he : e ∉ xs) {B : ℝ} {X : StateTest n} (hX : Observes B X) :
    (∫ d, actualChange M f xs e X d ∂draws n) =
      ∫ d, if start < prefixTime M f d xs then
        arrivalChange M (zeroed f) xs.toFinset
          (projectBirths xs.toFinset (prefixBirth M f d xs e)) (programLog M f d xs)
          e (prefixTime M f d xs) X else 0 ∂draws n := by
  refine (resample_coins e (actualChange_int M f xs e hX)).trans ?_
  apply integral_congr_ae
  filter_upwards [tapeBounded_ae n] with d hd
  exact actualChange_integral hn hf d hd hx he X

end
end Secretary.General.Forecast.Rings
