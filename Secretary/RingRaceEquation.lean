import Secretary.RingRaceRows

/-! The expectation over the counted program's late rows satisfies
the finite forward equation for every test of the visible set. -/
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


variable (q : State n) (e : Fin n) (X : Items n → ℝ)

def lateAverage (l : List (Fin n)) (V : Items n) (w t : ℝ) :=
  rowAverage fun x y => X (raceLoop M f q e x y t l w V)

theorem raceLoop_meas_test (l : List (Fin n)) (V : Items n) (w t : ℝ) :
    Measurable (Function.uncurry (fun x y => X (raceLoop M f q e x y t l w V))) :=
  (measurable_of_countable X).comp
    (raceLoop_meas M f q e measurable_fst measurable_snd measurable_const measurable_const l V)

theorem lateAverage_sub (l : List (Fin n)) (V : Items n) (w t a : ℝ) :
    rowAverage (fun x y => X (raceLoop M f q e x y t l w V) - a) =
      lateAverage M f q e X l V w t - a := by
  obtain ⟨U,_,hU⟩ := Finset.exists_max_image Finset.univ (fun W => ‖X W‖) Finset.univ_nonempty
  exact rowAverage_sub (raceLoop_meas_test M f q e X l V w t)
    (B:=‖X U‖) (fun _ _ => hU _ (Finset.mem_univ _)) _

theorem lateAverage_eq {l : List (Fin n)} (hl : l.Nodup) (V : Items n)
    {w t : ℝ} (ht : w ≤ t) :
    lateAverage M f q e X l V w t = raceMean M f q X l.length V (t-w) := by
  induction l generalizing w V with
  | nil => simp [lateAverage,rowAverage,raceLoop,raceMean]
  | cons j l ih =>
    obtain ⟨hj,hl⟩ := List.nodup_cons.mp hl
    let G := choices M f V q
    let F := fun x y => X (raceLoop M f q e x y t (j::l) w V) - X V
    have hm : Measurable (Function.uncurry F) :=
      (raceLoop_meas_test M f q e X (j::l) V w t).sub_const _
    obtain ⟨U,_,hU⟩ := Finset.exists_max_image Finset.univ (fun W => ‖X W - X V‖)
      Finset.univ_nonempty
    have hb : ∀ x y, ‖F x y‖ ≤ ‖X U - X V‖ := fun _ _ => hU _ (Finset.mem_univ _)
    apply (sub_left_inj (a:=X V)).mp
    rw [List.length_cons,raceMean_next M f q X l.length V e w t ht,
      ← lateAverage_sub,race_resample j hm hb]
    have he (u v : ℝ) :
        rowAverage (fun x y => F (Function.update x j u) (Function.update y j v)) =
          if G.Nonempty ∧ w < raceTime G w u ∧ raceTime G w u < t then
            raceMean M f q X l.length (V.erase (racePick G e v)) (t - raceTime G w u) - X V
          else 0 := by
      unfold F G
      simp only [raceLoop,Function.update_self,raceLoop_update M f q e _ _ _ _ _ hj]
      split
      next hg =>
        rw [lateAverage_sub,ih hl _ hg.2.2.le]
      next => simp [rowAverage]
    simp only [he,G]

theorem late_forward (V : Items n) (hq : q.1 ⊆ V) {w t : ℝ} (ht : w ≤ t) :
    IntervalIntegrable (fun s =>
      lateAverage M f q e (raceField M f q X) (List.finRange n) V w s) volume w t ∧
    lateAverage M f q e X (List.finRange n) V w t - X V =
      ∫ s in w..t, lateAverage M f q e (raceField M f q X) (List.finRange n) V w s := by
  let Y := raceField M f q X
  let F := raceMean M f q Y n V
  have he (s : ℝ) (hs : w ≤ s) :
      lateAverage M f q e Y (List.finRange n) V w s = F (s-w) := by
    rw [lateAverage_eq M f q e Y (List.nodup_finRange n) V hs,List.length_finRange]
  have hv : V.card ≤ n := by simpa using Finset.card_le_univ V
  have hc : Continuous F := raceMean_cont M f q Y n V
  have he' : (fun s => lateAverage M f q e Y (List.finRange n) V w s) =ᵐ[volume.restrict
      (Set.uIoc w t)] fun s => F (s-w) := by
    rw [Set.uIoc_of_le ht]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact he s hs.1.le
  have hi : Continuous (fun s => F (s-w)) := hc.comp (continuous_id'.sub continuous_const)
  refine ⟨(hi.intervalIntegrable _ _).congr_ae he'.symm,?_⟩
  rw [lateAverage_eq M f q e X (List.nodup_finRange n) V ht,List.length_finRange,
    raceMean_forward M f q X n V hq hv,intervalIntegral.integral_congr_ae_restrict he',
    intervalIntegral.integral_comp_sub_right F w,sub_self]

end
end Secretary.General.Forecast.Rings
