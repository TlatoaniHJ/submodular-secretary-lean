import Secretary.RingTrackedPivot

/-! Integrating the pivot test against the adaptive deletion law. -/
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

variable (x : Fin n) {w : Items n → Snapshot n → ℝ}

theorem quote_int (hb : ∀ S q, w S q ∈ Icc (0:ℝ) 1) (s t : ℝ) :
    Integrable (quote M f x w s t) (joint n) :=
  test_int x hb (a:=fun z => trace M f (altered M f x (record s z)))
    ((measurable_of_countable fun l => trace M f (altered M f x l)).comp (record_meas s)) t

theorem quote_mean (hb : ∀ S q, w S q ∈ Icc (0:ℝ) 1) (s t u : ℝ) (hu : start ≤ u) :
    (∫ z, included x (quote M f x w s t) u z ∂joint n) =
      horizon u * ∫ z, withoutPrice M f x w s t z ∂joint n := by
  let g := fun (z : Seeds n) (q : Snapshot n) =>
    if x ∈ shown z u then w (shown (hide x z) t) q else 0
  have hm (q : Snapshot n) : Measurable (fun z => g z q) :=
    (measurable_of_countable fun p : Items n × Items n =>
      if x ∈ p.1 then w p.2 q else 0).comp
      ((shown_meas (t:=fun _ => u) measurable_const).prodMk
        ((shown_meas (t:=fun _ => t) measurable_const).comp (hide_meas x)))
  have ha (z : Seeds n) (a : Slot n) : g (remove a.1 a.2 z) = g z := by
    have he (y : ℝ) : shown (remove a.1 a.2 z) y = shown z y := by
      ext j
      rw [shown_mem,shown_mem,remove_birth]
    funext q
    simp only [g,shown_hide,he]
  have hn (z : Seeds n) (q : Snapshot n) : 0 ≤ g z q := by
    unfold g
    split
    · exact (hb _ _).1
    exact le_rfl
  refine (altered_mean M f x s hm ha hn).trans ?_
  have he := separate x (born_meas (horizon u))
    (g:=withoutPrice M f x w s t) (fun z r => by simp [withoutPrice,hide])
  rw [born_probability (hor_mem hu)] at he
  refine Eq.trans ?_ he
  apply integral_congr_ae
  filter_upwards with z
  by_cases hi : x ∈ shown z u
  · have hi' : z x ∈ born (horizon u) := shown_mem.mp hi
    simp only [g,hi,↓reduceIte,Set.indicator_of_mem hi',one_mul,withoutPrice]
  have hi' : z x ∉ born (horizon u) := fun h => hi (shown_mem.mpr h)
  simp only [g,hi,↓reduceIte,Set.indicator_of_notMem hi',zero_mul]

variable (H G : Items n → Items n)

def pivotTest (S : Items n) (q : Snapshot n) : ℝ :=
  if x ∈ pivots M H G q (insert x S) then 1 else 0

theorem pivotTest_bound (S : Items n) (q : Snapshot n) :
    pivotTest M x H G S q ∈ Icc (0:ℝ) 1 := by
  unfold pivotTest
  split <;> simp

def probeCount (s t u : ℝ) (z : Seeds n) : ℝ :=
  (probed M f H G (record s z) (shown z t) ∩ shown z u).card

def pivotSum (s t : ℝ) :=
  ∑ i, ∫ z, withoutPrice M f i (pivotTest M i H G) s t z ∂joint n

theorem probeCount_eq (s t u : ℝ) (z : Seeds n) :
    probeCount M f H G s t u z =
      ∑ i, included i (quote M f i (pivotTest M i H G) s t) u z := by
  simp only [included,← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter]
  unfold probeCount quote pivotTest
  simp only [shown_hide,Finset.insert_erase_eq_insert]
  rw [Finset.sum_boole]
  congr 2
  ext i
  simp [probed,and_comm]

theorem probeCount_int (s t u : ℝ) : Integrable (probeCount M f H G s t u) (joint n) := by
  rw [show probeCount M f H G s t u = _ from funext (probeCount_eq M f H G s t u)]
  exact integrable_finsetSum _ fun i _ =>
    included_int i (quote_int M f i (pivotTest_bound M i H G) s t) u

theorem probeCount_mean (s t u : ℝ) (hu : start ≤ u) :
    (∫ z, probeCount M f H G s t u z ∂joint n) = horizon u * pivotSum M f H G s t := by
  simp_rw [probeCount_eq M f H G s t u]
  rw [integral_finsetSum _ (fun i _ => included_int i
    (quote_int M f i (pivotTest_bound M i H G) s t) u),pivotSum,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => quote_mean M f i (pivotTest_bound M i H G) s t u hu

end
end Secretary.General.Forecast.Rings
