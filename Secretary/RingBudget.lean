import Secretary.RingCharge

/-! Expected pivot contributions grow proportionally to the observation
horizon, since an omitted label's birth is independent of its deleted run. -/
open Set MeasureTheory ProbabilityTheory
open scoped NNReal
namespace Secretary.General.Forecast.Rings
open Combination Enclosure.Program
noncomputable section

open SubmodularSecretary
variable {n : ℕ} (M : Constraint n) (f : Objective n) (d : Fin n → ℝ)

def bornPivot (s t : ℝ) (i : Fin n) (z : Seeds n) :=
  if i ∈ shown z t then testPivot M f d s z i else 0

def deletedPivot (s : ℝ) (i : Fin n) (z : Seeds n) :=
  pivot M f d (shown (hide i z) s) (replay M f s (hide i z)) i

def budget (s : ℝ) := ∑ i, ∫ z, deletedPivot M f d s i z ∂joint n

theorem bornPivot_int (s t : ℝ) (i : Fin n) :
    Integrable (bornPivot M f d s t i) (joint n) := by
  have hm : Measurable (fun z => shadow M f i (record s z)) :=
    (measurable_of_countable (shadow M f i)).comp (record_meas s)
  exact finite_int (a:=fun z => (shown z t,shown z s,shadow M f i (record s z)))
    (fun p : Items n × Items n × State n => if i ∈ p.1 then pivot M f d p.2.1 p.2.2 i else 0)
    ((shown_meas (t:=fun _ => t) measurable_const).prodMk
      ((shown_meas (t:=fun _ => s) measurable_const).prodMk hm))

theorem bornPivot_mean (s t : ℝ) (ht : start ≤ t) (i : Fin n) :
    (∫ z, bornPivot M f d s t i z ∂joint n) =
      horizon t * ∫ z, deletedPivot M f d s i z ∂joint n := by
  let g := fun (z : Seeds n) (q : State n) =>
    if i ∈ shown z t then pivot M f d (shown z s) q i else 0
  have hm (q : State n) : Measurable (fun z => g z q) :=
    (measurable_of_countable fun p : Items n × Items n =>
      if i ∈ p.1 then pivot M f d p.2 q i else 0).comp
      ((shown_meas (t:=fun _ => t) measurable_const).prodMk (shown_meas measurable_const))
  have hb (z : Seeds n) (a : Slot n) : g (remove a.1 a.2 z) = g z := by
    have he (y : ℝ) : shown (remove a.1 a.2 z) y = shown z y := by
      ext j
      rw [shown_mem,shown_mem,remove_birth]
    funext q
    simp only [g,he]
  have hn (z : Seeds n) (q : State n) : 0 ≤ g z q := by
    unfold g
    split
    · exact le_max_left _ _
    exact le_rfl
  refine (shadow_mean M f i s hm hb hn).trans ?_
  have he := separate i (born_meas (horizon t)) (g:=deletedPivot M f d s i)
    (fun z r => by simp [deletedPivot,hide])
  rw [born_probability (hor_mem ht)] at he
  refine Eq.trans ?_ he
  apply integral_congr_ae
  filter_upwards with z
  by_cases hi : i ∈ shown z t
  · have hi' : z i ∈ born (horizon t) := shown_mem.mp hi
    simp only [g,hi,↓reduceIte,Set.indicator_of_mem hi',one_mul,deletedPivot,shown_hide,
      pivot,Finset.insert_erase_eq_insert,Finset.erase_idem]
  have hi' : z i ∉ born (horizon t) := fun h => hi (shown_mem.mpr h)
  simp only [g,hi,↓reduceIte,Set.indicator_of_notMem hi',zero_mul]

theorem totalPivot_sum (s t : ℝ) (z : Seeds n) :
    totalPivot M f d s t z = ∑ i, bornPivot M f d s t i z := by
  simp only [bornPivot,← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter]
  rfl

theorem totalPivot_int (s t : ℝ) : Integrable (totalPivot M f d s t) (joint n) := by
  rw [show totalPivot M f d s t = fun z => ∑ i, bornPivot M f d s t i z from
    funext (totalPivot_sum M f d s t)]
  exact integrable_finsetSum _ fun i _ => bornPivot_int M f d s t i

theorem totalPivot_mean (s t : ℝ) (ht : start ≤ t) :
    (∫ z, totalPivot M f d s t z ∂joint n) = horizon t * budget M f d s := by
  simp_rw [totalPivot_sum M f d s t]
  rw [integral_finsetSum _ (fun i _ => bornPivot_int M f d s t i),budget,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => bornPivot_mean M f d s t ht i

variable {f d} {O : Items n} {s t : ℝ}

theorem budget_bound (hn : Normalized f) (hf : Submodular f) (hd : Caps f O d)
    (hs : start ≤ s) : horizon s * budget M f d s ≤ N M f d s + R M f d s := by
  rw [← totalPivot_mean M f d s s hs,N,R,← integral_add (excess_int M hn hf hd s)
    (area_int M f d s)]
  apply integral_mono_ae (totalPivot_int M f d s s)
    ((excess_int M hn hf hd s).add (area_int M f d s))
  exact fresh.mono fun _ hz => totalPivot_bound M hf hd.nonneg hz s

end
end Secretary.General.Forecast.Rings
