import Secretary.RingRemoval
import Secretary.RingFreeze

/-! A measurable contribution associated to a marked ring. -/
open Set MeasureTheory ProbabilityTheory
open scoped NNReal
namespace Secretary.General.Forecast.Rings
open Combination Enclosure.Program
noncomputable section

open SubmodularSecretary
variable {n : ℕ} (M : Constraint n) (f : Objective n) (d : Fin n → ℝ)

def award (i : Fin n) (S : Items n) (q : State n) :=
  if i ∈ choices M f S q then max 0 (gain f q.2 i - d i) else 0

theorem award_nonneg (i : Fin n) (S : Items n) (q : State n) :
    0 ≤ award M f d i S q := by
  unfold award
  split
  · exact le_max_left _ _
  exact le_rfl

theorem award_hidden {i : Fin n} {S : Items n} {q : State n}
    (hq : Valid M q) (hs : q.1 ⊆ S) (hi : i ∉ S) : award M f d i S q = 0 := by
  have h := (Arrival.nominee_basis M S q.1 S (fun j => f (insert j q.2))
    hs Finset.Subset.rfl hq.2).1
  exact ite_eq_right fun hh => hi (Finset.mem_sdiff.mp (h hh)).1

theorem award_sum (S : Items n) (q : State n) :
    ∑ i, award M f d i S q = nomineesValue M f d q S := by
  simp only [award,← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter]
  rfl

theorem award_step (hd : ∀ i, 0 ≤ d i) (z : Seeds n) (a : Slot n) (q : State n) :
    award M f d a.1 (shown z (time z a)) q = extra f d q (step M f z q a) a.1 := by
  unfold award extra step purchase gain
  split
  · dsimp
    split
    next h => rw [max_eq_right (sub_nonneg.mpr h.le)]
    next h => rw [max_eq_left (sub_nonpos.mpr (le_of_not_gt h)),sub_self]
  · rw [sub_self,max_eq_left (sub_nonpos.mpr (hd _))]

theorem accumulated_zero (z : Seeds n) (l : List (Slot n)) (q : State n) :
    accumulated M f 0 z q l = f (l.foldl (step M f z) q).2 - f q.2 := by
  induction l generalizing q with
  | nil => simp [accumulated]
  | cons a l ih =>
    simp only [accumulated,ih,extra,Pi.zero_apply,sub_zero,List.foldl_cons,
      max_eq_right (sub_nonneg.mpr (step_grows z M f a q).2)]
    ring

theorem G_as_N (hn : Normalized f) : G M f = N M f 0 := by
  ext t
  unfold G N excess
  simp only [accumulated_zero,show f ∅ = 0 from hn,sub_zero]
  rfl

def stateAt (z : Seeds n) (y : ℝ) :=
  ((schedule 1 z).filter (through z y)).foldl (step M f z) (∅,∅)

theorem stateAt_eq (z : Seeds n) {y : ℝ} (hy : y ≤ 1) :
    stateAt M f z y = replay M f y z := by
  rw [stateAt,schedule,filter_sort,raw_filter z hy]
  rfl

theorem through_meas (l : List (Slot n)) :
    Measurable (fun p : Seeds n × ℝ => l.filter (through p.1 p.2)) := by
  induction l with
  | nil => exact measurable_const
  | cons a l ih =>
    simp only [List.filter_cons,through,decide_eq_true_eq]
    exact Measurable.ite (measurableSet_le ((time_meas a).comp measurable_fst) measurable_snd)
      ((measurable_of_countable (List.cons a)).comp ih) ih

theorem stateAt_meas : Measurable (Function.uncurry (stateAt M f)) := by
  have hm : Measurable (fun p : Seeds n × ℝ => (schedule 1 p.1).filter (through p.1 p.2)) :=
    along (f:=fun p l => l.filter (through p.1 p.2)) ((schedule_meas 1).comp measurable_fst)
      through_meas
  exact along (f:=fun p l => l.foldl (step M f p.1) (∅,∅)) hm fun l =>
    (fold_meas M f _ l).comp measurable_fst

theorem shown_joint : Measurable (Function.uncurry (@shown n)) := by
  rw [measurable_finset_iff]
  intro i
  simp only [Function.uncurry,shown_mem]
  have hm : Measurable (fun z : Seeds n => z i) := measurable_pi_apply i
  exact measurableSet_setOfPred.mp (measurableSet_le (hm.fst.comp measurable_fst)
    (horizon_meas.comp measurable_snd))

def instant (i : Fin n) (z : Seeds n) (y : ℝ) :=
  award M f d i (shown z y) (stateAt M f z y)

theorem instant_meas (i : Fin n) : Measurable (Function.uncurry (instant M f d i)) :=
  (measurable_of_countable (Function.uncurry (award M f d i))).comp
    (shown_joint.prodMk (stateAt_meas M f))

theorem instant_int (i : Fin n) (y : ℝ) :
    Integrable (fun z => instant M f d i z y) (joint n) :=
  finite_int (a:=fun z => (shown z y,stateAt M f z y))
    (fun p : Items n × State n => award M f d i p.1 p.2)
    ((shown_meas (t:=fun _ => y) measurable_const).prodMk
      ((stateAt_meas M f).of_uncurry_right (y:=y)))

def cut (i : Fin n) (s : ℝ) (z : Seeds n) (y : ℝ) :=
  if y ∈ Ioc start s then instant M f d i z y else 0

theorem cut_meas (i : Fin n) (s : ℝ) : Measurable (Function.uncurry (cut M f d i s)) :=
  Measurable.ite (measurableSet_Ioc.preimage measurable_snd) (instant_meas M f d i) measurable_const

theorem cut_nonneg (i : Fin n) (s : ℝ) (z : Seeds n) (y : ℝ) : 0 ≤ cut M f d i s z y := by
  unfold cut
  split
  · exact award_nonneg _ _ _ _ _ _
  exact le_rfl

theorem cut_int (i : Fin n) (s y : ℝ) :
    Integrable (fun z => cut M f d i s z y) (joint n) := by
  by_cases h : y ∈ Ioc start s
  · simp only [cut,h,↓reduceIte]
    exact instant_int M f d i y
  simp only [cut,h,↓reduceIte]
  exact integrable_const _

end
end Secretary.General.Forecast.Rings
