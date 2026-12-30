import Secretary.RingHeight

/-! Averaging the fixed-height scan at two different birth horizons. -/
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
open Payments.Track
variable (H : Items n → Items n)

def seenCount (s t u : ℝ) (z : Seeds n) : ℝ :=
  (tested M f H (record s z) (shown z t) ∩ shown z u).card

def level (s t : ℝ) := ∫ z, observed M f H (record s z) (shown z t) ∂joint n

def testAt (x : Fin n) (S : Items n) (q : State n) : ℝ :=
  if x ∈ scanned M H q (insert x S) then 1 else 0

def seenOne (x : Fin n) (s t u : ℝ) (z : Seeds n) :=
  if x ∈ shown z u then
    testAt M H x (shown z t) (shadow M f x (record s z)) else 0

def allowance (s t : ℝ) := ∑ x, ∫ z,
  testAt M H x (shown (hide x z) t) (replay M f s (hide x z)) ∂joint n

theorem observed_int (s t : ℝ) :
    Integrable (fun z => observed M f H (record s z) (shown z t)) (joint n) := by
  have he : Measurable (fun z => observed M f H (record s z) (shown z t)) :=
    along (f:=fun z S => observed M f H (record s z) S)
      (shown_meas (t:=fun _ => t) measurable_const)
      (fun S => (measurable_of_countable (fun l => observed M f H l S)).comp (record_meas s))
  apply Integrable.of_bound he.aestronglyMeasurable ((n:ℝ) + n)
  filter_upwards with z
  have hb (S : Items n) : (S.card : ℝ) ≤ n := by
    exact_mod_cast (Finset.card_le_univ S).trans_eq (Fintype.card_fin n)
  unfold observed
  rw [Real.norm_of_nonneg (by positivity)]
  exact add_le_add (hb _) (hb _)

theorem seenOne_int (x : Fin n) (s t u : ℝ) : Integrable (seenOne M f H x s t u) (joint n) := by
  exact finite_int (a:=fun z => (shown z u,shown z t,shadow M f x (record s z)))
    (fun p : Items n × Items n × State n => if x ∈ p.1 then testAt M H x p.2.1 p.2.2 else 0)
    ((shown_meas (t:=fun _ => u) measurable_const).prodMk
      ((shown_meas (t:=fun _ => t) measurable_const).prodMk
        ((measurable_of_countable (shadow M f x)).comp (record_meas s))))

theorem seenCount_eq (s t u : ℝ) (z : Seeds n) :
    seenCount M f H s t u z = ∑ x, seenOne M f H x s t u z := by
  simp only [seenOne,← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter]
  unfold seenCount testAt tested
  rw [Finset.sum_boole]
  congr 2
  ext x
  simp [and_comm]

theorem seenOne_mean (x : Fin n) (s t u : ℝ) (hu : start ≤ u) :
    (∫ z, seenOne M f H x s t u z ∂joint n) =
      horizon u * ∫ z, testAt M H x (shown (hide x z) t) (replay M f s (hide x z)) ∂joint n := by
  let g := fun (z : Seeds n) (q : State n) =>
    if x ∈ shown z u then testAt M H x (shown z t) q else 0
  have hm (q : State n) : Measurable (fun z => g z q) :=
    (measurable_of_countable fun p : Items n × Items n =>
      if x ∈ p.1 then testAt M H x p.2 q else 0).comp
      ((shown_meas (t:=fun _ => u) measurable_const).prodMk (shown_meas measurable_const))
  have hb (z : Seeds n) (a : Slot n) : g (remove a.1 a.2 z) = g z := by
    have he (y : ℝ) : shown (remove a.1 a.2 z) y = shown z y := by
      ext j
      rw [shown_mem,shown_mem,remove_birth]
    funext q
    simp only [g,he]
  have hn (z : Seeds n) (q : State n) : 0 ≤ g z q := by
    unfold g testAt
    split_ifs <;> norm_num
  refine (shadow_mean M f x s hm hb hn).trans ?_
  have he := separate x (born_meas (horizon u))
    (g:=fun z => testAt M H x (shown (hide x z) t) (replay M f s (hide x z)))
    (fun z r => by simp [hide])
  rw [born_probability (hor_mem hu)] at he
  refine Eq.trans ?_ he
  apply integral_congr_ae
  filter_upwards with z
  by_cases hi : x ∈ shown z u
  · have hi' : z x ∈ born (horizon u) := shown_mem.mp hi
    simp only [g,hi,↓reduceIte,Set.indicator_of_mem hi',one_mul,shown_hide,testAt,
      Finset.insert_erase_eq_insert]
  have hi' : z x ∉ born (horizon u) := fun h => hi (shown_mem.mpr h)
  simp only [g,hi,↓reduceIte,Set.indicator_of_notMem hi',zero_mul]

theorem seenCount_int (s t u : ℝ) : Integrable (seenCount M f H s t u) (joint n) := by
  rw [show seenCount M f H s t u = _ from funext (seenCount_eq M f H s t u)]
  exact integrable_finsetSum _ fun x _ => seenOne_int M f H x s t u

theorem seenCount_mean (s t u : ℝ) (hu : start ≤ u) :
    (∫ z, seenCount M f H s t u z ∂joint n) = horizon u * allowance M f H s t := by
  simp_rw [seenCount_eq M f H s t u]
  rw [integral_finsetSum _ (fun i _ => seenOne_int M f H i s t u),allowance,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => seenOne_mean M f H i s t u hu

variable {H} {s t : ℝ}

theorem level_bound (hh : Antitone H) (hs : start ≤ s) (hst : s ≤ t) :
    level M f H s t ≤ horizon t / horizon s * level M f H s s := by
  have hg (z : Seeds n) : Growing (record s z) := growing_marks z _ (plan_order s z)
  have hm (z : Seeds n) := shown_mono z hst
  have he : horizon s * allowance M f H s t ≤ level M f H s s := by
    rw [← seenCount_mean M f H s t s hs,level]
    apply integral_mono (seenCount_int M f H s t s) (observed_int M f H s s)
    exact fun z => early_size M f hh (hg z) (hm z)
  have hi := observed_int M f H s
  have hj := seenCount_int M f H s t
  have ha : level M f H s t + horizon s * allowance M f H s t ≤
      level M f H s s + horizon t * allowance M f H s t := by
    rw [← seenCount_mean M f H s t s hs,← seenCount_mean M f H s t t (hs.trans hst),level,level,
      ← integral_add (hi t) (hj s),← integral_add (hi s) (hj t)]
    apply integral_mono_ae ((hi t).add (hj s)) ((hi s).add (hj t))
    filter_upwards [fresh] with z hz
    have hb := (replay_valid M f s z).2
    rw [← replay_record M f hz] at hb
    exact observed_growth M f H (hg z) (hm z) hb
  have hp : 0 < horizon s := start_lt.1.trans_le (hor_range hs).1
  rw [div_mul_eq_mul_div,le_div_iff₀ hp]
  linarith only [mul_le_mul_of_nonneg_right ha hp.le,
    mul_le_mul_of_nonneg_left he (sub_nonneg.mpr (horizon_mono hst))]

variable (d : Fin n → ℝ)

def exteriors (u : ℝ) (A : Items n) :=
  Finset.univ.filter fun i => u ∈ Ioc (d i) (gain f A i)

def owners (u : ℝ) (A : Items n) :=
  Finset.univ.filter fun i => u ∈ Ioc (0:ℝ) (min (d i) (gain f A i))

theorem level_rank (H : Items n → Items n) (s t : ℝ) :
    level M f H s t = ∫ z,
      let q := replay M f s z
      ((peaks M f H (record s z)).card : ℝ) +
        ((M.rank (q.1 ∪ eligible H q (shown z t)) : ℝ) - M.rank q.1) ∂joint n := by
  unfold level
  apply integral_congr_ae
  filter_upwards [fresh] with z hz
  simp only [observed,← replay_record M f hz s,← scanned_size,Nat.cast_add,add_sub_cancel_right]

variable {f}

/-- mg:lem:debits (a) at the chosen height. -/
theorem exterior_debit (hf : Submodular f) (u : ℝ) (hs : start ≤ s) (hst : s ≤ t) :
    level M f (exteriors f d u) s t ≤
      horizon t / horizon s * level M f (exteriors f d u) s s := by
  refine level_bound M f ?_ hs hst
  intro A B h i hi
  obtain ⟨hm,hl,hu⟩ := Finset.mem_filter.mp hi
  exact Finset.mem_filter.mpr ⟨hm,hl,hu.trans (gain_mono hf h i)⟩

/-- mg:eq:capped-debit at the chosen height. -/
theorem capped_debit (hf : Submodular f) (u : ℝ) (hs : start ≤ s) (hst : s ≤ t) :
    level M f (owners f d u) s t ≤
      horizon t / horizon s * level M f (owners f d u) s s := by
  refine level_bound M f ?_ hs hst
  intro A B h i hi
  obtain ⟨hm,hl,hu⟩ := Finset.mem_filter.mp hi
  exact Finset.mem_filter.mpr ⟨hm,hl,hu.trans (min_le_min le_rfl (gain_mono hf h i))⟩

end
end Secretary.General.Forecast.Rings
