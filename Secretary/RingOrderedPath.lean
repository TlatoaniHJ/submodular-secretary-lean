import Secretary.RingRemaining

/-! The change of the ordered maximum from any intermediate date
to the final horizon is controlled by the two sums of posted costs. -/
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

variable {s t : ℝ} {z : Seeds n} {a : Slot n}

def afterDate (s y : ℝ) := if s < y then (1:ℝ) else 0

theorem afterDate_weight (s t : ℝ) : TestWeight (afterDate s) t := by
  refine ⟨Measurable.ite measurableSet_Ioi measurable_const measurable_const,
    fun y _ => ?_,1,fun y _ => ?_⟩ <;> unfold afterDate <;> split <;> simp

variable (O : Items n) (d : Fin n → ℝ)

def postedAt (s t : ℝ) (A : Assessment n) :=
  posted (weightedFees (assess M f O A t) (afterDate s) t)

theorem postedAt_eq (A : Assessment n) (hz : Fresh z) (ht : t ≤ 1)
    {l r : List (Slot n)} (hl : schedule t z = l ++ a :: r) (hs : s < time z a) :
    postedAt M f O s t A z a =
      A a.1 (l.foldl (step M f z) (∅,∅)) (shown z (time z a)) (shown z t)
        (suffixOptions O r) := by
  rw [postedAt,posted_eq M f O A _ hz ht hl,afterDate,ite_eq_left hs,one_mul,after_mark O hz hl]

theorem postedAt_le (A : Assessment n) (ha : BoundedFee (assess M f O A t))
    (s : ℝ) (l r : List (Slot n)) (hl : schedule t z = l ++ r) :
    ∑ a ∈ r.toFinset, postedAt M f O s t A z a ≤
      fees (weightedFees (assess M f O A t) (afterDate s) t) z := by
  rw [fees_slots]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
  · intro b hb
    apply mem_allSlots.mpr
    have he : b ∈ schedule t z := by rw [hl]; exact List.mem_append_right _ (List.mem_toFinset.mp hb)
    exact (mem_schedule.mp he).1
  intro b _ _
  exact (ha.weighted (afterDate_weight s t)).nonneg _ _ _

variable {f O d}

theorem ordered_suffix (hf : Submodular f) (hd : Caps f O d) (hz : Fresh z) (ht : t ≤ 1)
    (l r : List (Slot n)) (hl : schedule t z = l ++ r) (hs : ∀ a ∈ r, s < time z a) :
    forecastWorth M f O d (l.foldl (step M f z) (∅,∅)) (shown z t) (suffixOptions O r) ≤
      orderedValue M f O d t t z +
        (∑ a ∈ r.toFinset, postedAt M f O s t (contractFee M f O d) z a) +
        ∑ a ∈ r.toFinset, postedAt M f O s t (orderedFee M f O d) z a := by
  induction r generalizing l with
  | nil =>
    rw [List.append_nil] at hl
    have he : suffixOptions O [] = options O t t z := by
      ext i
      simp [suffixOptions,options,quiet,avoids,active]
    simp [orderedValue,replay,hl,he]
  | cons a r ih =>
    have hn := schedule_nodup t z
    rw [hl,List.nodup_append] at hn
    have hne : a ∉ r.toFinset := by simpa using (List.nodup_cons.mp hn.2.1).1
    have hv := replay_valid M f (time z a) (remove a.1 a.2 z)
    have he : shown (remove a.1 a.2 z) (time z a) = shown z (time z a) := by
      ext i
      rw [shown_mem,shown_mem,remove_birth]
    rw [replay_remove M f hz hl,he] at hv
    have hk := forecastWorth_step M hf hd hv.1 hv.2 (shown z t) (suffixOptions O r) a.1
    have hp := ih (l ++ [a]) (by simpa using hl) (fun b hb => hs b (List.mem_cons_of_mem _ hb))
    rw [List.foldl_append,List.foldl_cons,List.foldl_nil,step] at hp
    have hx := hs a (by simp)
    rw [suffixOptions_cons,List.toFinset_cons,Finset.sum_insert hne,Finset.sum_insert hne,
      postedAt_eq M f O _ hz ht hl hx,postedAt_eq M f O _ hz ht hl hx]
    linarith only [hp,hk]

theorem ordered_path (hf : Submodular f) (hd : Caps f O d) (hz : Fresh z) (hs : start ≤ s)
    (h : s ≤ t) (ht : t ≤ 1) :
    orderedValue M f O d s t z ≤ orderedValue M f O d t t z +
      contractSpend M f O d (afterDate s) t z + orderedSpend M f O d (afterDate s) t z := by
  obtain ⟨r,hr⟩ := schedule_prefix z h
  have hh := schedule_suffix hr.symm
  have he := ordered_suffix M hf hd hz ht _ _ hr.symm (s:=s) (fun b hb => ((hh b).mp hb).2)
  rw [suffixOptions_eq O hs hh] at he
  exact he.trans (add_le_add (add_le_add le_rfl
    (postedAt_le M f O _ (contractFee_bounded M f O d t) s _ _ hr.symm))
    (postedAt_le M f O _ (orderedFee_bounded M f O d t) s _ _ hr.symm))

theorem ordered_path_mean (hf : Submodular f) (hd : Caps f O d) (hs : start ≤ s)
    (h : s ≤ t) (ht : t ≤ 1) :
    orderedMean M f O d t s ≤ orderedMean M f O d t t +
      (∫ z, contractSpend M f O d (afterDate s) t z ∂joint n) +
      ∫ z, orderedSpend M f O d (afterDate s) t z ∂joint n := by
  have hi := orderedValue_int M f O d t t
  have hj := contractSpend_int M f O d (afterDate_weight s t)
  have hk := orderedSpend_int M f O d (afterDate_weight s t)
  unfold orderedMean
  rw [← integral_add hi hj,← integral_add (hi.fun_add hj) hk]
  exact integral_mono_ae (orderedValue_int M f O d s t) ((hi.fun_add hj).fun_add hk)
    (fresh.mono fun _ hz => ordered_path M hf hd hz hs h ht)


end
end Secretary.General.Forecast.Rings
