import Secretary.RingSuffix

/-! Expected contraction costs over an arbitrary interval. Adding
the accumulated residual rank at the nominee rate makes the expected
potential nondecreasing, for either choice of scan. -/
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

variable (H G : Items n → Items n)

def poolMean (s t : ℝ) :=
  ∫ z, poolRank M H G (runList M f (record s z)) (shown z t) ∂joint n

def rankRate (t s : ℝ) := speed s * poolMean M f H G s t

def ownerMean (s t : ℝ) :=
  ∫ z, ((live M f G (record s z) (shown z t)).card : ℝ) +
    (peaks M f G (record s z)).card ∂joint n

def potentialMean (b : Bool) (s t : ℝ) :=
  ∫ z, potential M f H G b (record s z) (shown z t) ∂joint n

def drift (b : Bool) (t s : ℝ) :=
  potentialMean M f H G b s t + cum start (rankRate M f H G t) s

theorem sample_int (F : State n → Items n → ℝ) (s t : ℝ) :
    Integrable (fun z => F (runList M f (record s z)) (shown z t)) (joint n) :=
  finite_int (a:=fun z => (runList M f (record s z),shown z t))
    (Function.uncurry F) (((measurable_of_countable (runList M f)).comp (record_meas s)).prodMk
      (shown_meas (t:=fun _ => t) measurable_const))

theorem poolMean_int (t : ℝ) : FiniteInt (fun s => poolMean M f H G s t) := by
  have hm : Measurable (fun s => poolMean M f H G (min s 1) t) := by
    unfold poolMean
    have m := (mean_joint (n:=n) (fun l T => poolRank M H G (runList M f l) T)).comp
      (show Measurable (fun s : ℝ => (s,t)) from measurable_id.prodMk measurable_const)
    exact m
  obtain ⟨B,hb⟩ := (Set.finite_range fun p : State n × Items n =>
    ‖poolRank M H G p.1 p.2‖).bddAbove
  have hi : FiniteInt (fun s => poolMean M f H G (min s 1) t) := by
    rw [FiniteInt,intervalIntegrable_iff_integrableOn_Ioc_of_le span]
    apply Integrable.of_bound hm.aestronglyMeasurable B
    filter_upwards with s
    refine le_trans (b:=B * (joint n).real Set.univ) ?_ (by simp)
    unfold poolMean
    apply norm_integral_le_of_norm_le_const
    filter_upwards with z
    exact hb ⟨(runList M f (record (min s 1) z),shown z t),rfl⟩
  apply hi.congr
  intro s hs
  rw [uIoc_of_le span] at hs
  simp [min_eq_left hs.2]

theorem rankRate_int (t : ℝ) : FiniteInt (rankRate M f H G t) :=
  (poolMean_int M f H G t).continuousOn_mul speed_cont

theorem ownerMean_int (s t : ℝ) :
    Integrable (fun z => ((live M f G (record s z) (shown z t)).card : ℝ) +
      (peaks M f G (record s z)).card) (joint n) :=
  (sample_int M f (fun q T => ((G q.2 ∩ T).card : ℝ)) s t).add
    (finite_int (a:=fun z => peaks M f G (record s z)) (fun T => (T.card : ℝ))
      ((measurable_of_countable (peaks M f G)).comp (record_meas s)))

theorem potential_integral (b : Bool) (s t : ℝ) :
    Integrable (fun z => potential M f H G b (record s z) (shown z t)) (joint n) ∧
      potentialMean M f H G b s t =
        poolMean M f H G s t - ownerMean M f G s t -
        (if b then jointMean M f H G s t t else level M f H s t) := by
  have hi := sample_int M f (poolRank M H G) s t
  have hj := ownerMean_int M f G s t
  let F := fun z => if b then jointRank M H G (atTime M f s z) (shown z t) (shown z t)
    else observed M f H (record s z) (shown z t)
  have hk : Integrable F (joint n) := by
    cases b
    · exact observed_int M f H s t
    exact jointMean_int M f H G s t t
  have he (z : Seeds n) : potential M f H G b (record s z) (shown z t) =
      poolRank M H G (runList M f (record s z)) (shown z t) -
        (((live M f G (record s z) (shown z t)).card : ℝ) +
          (peaks M f G (record s z)).card) - F z := by
    simp only [potential,due,F,atTime,poolRank]
    ring
  unfold potentialMean
  simp_rw [he]
  refine ⟨(hi.sub hj).sub hk,?_⟩
  rw [integral_sub (hi.sub' hj) hk,integral_sub hi hj]
  cases b <;> rfl

theorem tollRate_sum (t : ℝ) {s : ℝ} (hs : s ∈ Icc start 1) :
    ∑ i, tollRate M f H G i t s ≤ rankRate M f H G t s := by
  unfold tollRate rankRate poolMean
  rw [← Finset.mul_sum,← integral_finsetSum _ (fun i _ => tollAt_int M f H G i t s)]
  refine mul_le_mul_of_nonneg_left (integral_mono_ae
    (integrable_finsetSum _ (fun i _ => tollAt_int M f H G i t s))
    (sample_int M f (poolRank M H G) s t) ?_) (speed_positive hs.1).le
  filter_upwards [fresh] with z hz
  simp only [tollAt,min_eq_left hs.2,replay_record M f hz]
  exact toll_sum M f H G (replay_valid M f s z).1 (replay_valid M f s z).2 _

theorem potential_expectation (hb : BandConditions M f H G) {x u t : ℝ}
    (hx : start ≤ x) (h : x ≤ u) (hu : u ≤ 1) (ht : u ≤ t) (b : Bool) :
    potentialMean M f H G b x t ≤ potentialMean M f H G b u t +
      ∫ s in x..u, rankRate M f H G t s := by
  have hf (i : Fin n) := clockToll_int M f H G i t x u
  have hi := (potential_integral M f H G b x t).1
  have hj := (potential_integral M f H G b u t).1
  have he := integral_mono_ae hi (hj.fun_add (integrable_finsetSum Finset.univ (fun i _ => hf i)))
    (fresh.mono fun _ hz => potential_path M f H G hb hz h hu ht b)
  rw [integral_add hj (integrable_finsetSum Finset.univ (fun i _ => hf i)),
    integral_finsetSum _ (fun i _ => hf i)] at he
  refine he.trans (add_le_add_right ?_ _)
  have hs (i : Fin n) := (tollRate_int M f H G i t).mono_set (on_tail hx h hu)
  simp_rw [fun i => clockToll_mean M f H G i t hx h hu]
  rw [← intervalIntegral.integral_finsetSum (f:=fun i => tollRate M f H G i t)
    (fun i _ => hs i)]
  have hi' := IntervalIntegrable.sum Finset.univ (fun i _ => hs i)
  refine intervalIntegral.integral_mono_on h ?_
    ((rankRate_int M f H G t).mono_set (on_tail hx h hu))
    (fun s hh => tollRate_sum M f H G t ⟨hx.trans hh.1,hh.2.trans hu⟩)
  exact hi'.congr fun s _ => Finset.sum_apply _ _ _

theorem drift_mono (hb : BandConditions M f H G) {t : ℝ} (ht : t ≤ 1) (b : Bool) :
    MonotoneOn (drift M f H G b t) (Icc start t) := by
  intro x hx u hu h
  have h₁ := potential_expectation M f H G hb hx.1 h (hu.2.trans ht) hu.2 b
  have hi := rankRate_int M f H G t
  have h₂ := intervalIntegral.integral_add_adjacent_intervals
    (hi.mono_set (on_tail le_rfl hx.1 (hx.2.trans ht)))
    (hi.mono_set (on_tail hx.1 h (hu.2.trans ht)))
  unfold drift cum
  linarith only [h₁,h₂]

theorem drift_start (hb : BandConditions M f H G) (t : ℝ) :
    drift M f H G true t start = 0 := by
  have h (z : Seeds n) : plan start z = [] := by
    refine List.eq_nil_iff_forall_not_mem.mpr fun a ha => ?_
    have ht := (mem_plan.mp ha).2
    exact ht.1.not_ge ht.2
  simp [drift,potentialMean,cum,record,h,show ∀ z : Seeds n, marks z [] = [] from fun _ => rfl,
    potential_initial M f H G hb.indep]

end
end Secretary.General.Forecast.Rings
