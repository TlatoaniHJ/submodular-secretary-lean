import Secretary.RingFixedWait

/-! Iterate the two history operators on any prescribed chronological
list. No cache, oracle rows or private tape appear in this recursion. -/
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
variable (b : RaceRow n) (xs : List (Fin n))

def lastSeen : ℝ :=
  xs.reverseRecOn start fun _ i _ => max start (b i)

def onArrival (e : Fin n) (X : StateTest n) :=
  if b e ≤ start then atEntry xs.toFinset e (b e) X else
    waitTest M f xs.toFinset e (lastSeen b xs) (b e)
      (enter M f xs.toFinset e (b e) X)

def scheduleMean : StateTest n → ℝ :=
  List.reverseRecOn (motive:=fun _ => StateTest n → ℝ) xs
    (fun X => X (projectBirths ∅ 0) [])
    (fun ys e μ X => μ (onArrival M f b ys e X))

theorem schedule_snoc (e : Fin n) (X : StateTest n) :
    scheduleMean M f b (xs ++ [e]) X =
      scheduleMean M f b xs (onArrival M f b xs e X) := by
  rw [scheduleMean,List.reverseRecOn_concat]
  rfl

variable {M f b xs} {c : RaceRow n} {e : Fin n}

theorem onArrival_obs (M : Constraint n) (f : Objective n) (he : e ∉ xs) (ht : b e ≤ 1)
    {B : ℝ} {X : StateTest n} (h : Observes B X) :
    Observes (B+(B+B)) (onArrival M f b xs e X) := by
  unfold onArrival
  split
  · have h₀ := entry_observes e xs.toFinset (b e) h
    have hb := (norm_nonneg _).trans (h.2 0 [])
    exact ⟨h₀.1, fun _ _ => (h₀.2 _ _).trans (le_add_of_nonneg_right (add_nonneg hb hb))⟩
  · exact waitTest_obs M f _ _ _ _ (enter_obs M f
      (fun hh => he (List.mem_toFinset.mp hh)) ht h)

theorem aligned_end (h : (xs ++ [e]).map b <+: orderedTimes c) :
    xs.map b <+: orderedTimes c ∧ nextTime c xs = b e := by
  obtain ⟨ys,hy⟩ := h
  simp only [List.map_append,List.map_cons,List.map_nil,List.append_assoc,
    List.singleton_append] at hy
  exact ⟨⟨b e :: ys,hy⟩,by rw [nextTime,← hy,List.drop_left' (List.length_map ..)]; rfl⟩

theorem aligned_previous (h : xs.map b <+: orderedTimes c) :
    previousTime c xs = lastSeen b xs := by
  induction xs using List.reverseRecOn with
  | nil => simp [previousTime,lastSeen]
  | append_singleton ys i _ =>
    rw [previousTime,lastSeen,List.reverseRecOn_concat,List.reverseRecOn_concat,
      (aligned_end h).2]

theorem aligned_lt (hc : Function.Injective c) (h : (xs ++ [e]).map b <+: orderedTimes c)
    (ht : start < b e) : previousTime c xs < nextTime c xs := by
  have hs : (orderedTimes c).Pairwise (· ≤ ·) := by
    simpa only [orderedTimes,decide_eq_true_eq] using
      List.pairwise_mergeSort (le:=fun a b : ℝ => decide (a ≤ b))
        (by simp only [decide_eq_true_eq]; exact fun _ _ _ => le_trans)
        (by simp only [Bool.or_eq_true,decide_eq_true_eq]; exact le_total)
        ((List.finRange n).map c)
  have hd : (orderedTimes c).Nodup :=
    List.nodup_mergeSort.mpr ((List.nodup_finRange n).map hc)
  have ho : ((xs ++ [e]).map b).Pairwise (· < ·) :=
    ((hs.and hd).imp (fun h => lt_of_le_of_ne h.1 h.2)).sublist h.sublist
  rw [(aligned_end h).2,aligned_previous (aligned_end h).1]
  rw [List.map_append] at ho
  have hp := (List.pairwise_append.mp ho).2.2
  clear ho h
  induction xs using List.reverseRecOn with
  | nil => simpa [lastSeen]
  | append_singleton ys i _ =>
    rw [lastSeen,List.reverseRecOn_concat]
    exact max_lt ht (hp (b i) (List.mem_map.mpr ⟨i,by simp,rfl⟩) _ (by simp))

theorem fixed_scheduled (hn : Nonnegative f) (hf : Submodular f)
    (hc : ∀ i, c i ∈ Icc (0:ℝ) 1) (hd : Function.Injective c)
    (hx : xs.Nodup) (ha : xs.map b <+: orderedTimes c)
    {B : ℝ} {X : StateTest n} (h : Observes B X) :
    fixedMean M f c xs X = scheduleMean M (zeroed f) b xs X := by
  induction xs using List.reverseRecOn generalizing B X with
  | nil =>
    let := draws_probability n
    simp only [fixedMean,atPrefix,programLog,scheduleMean,List.reverseRecOn_nil,
      List.toFinset_nil]
    change (∫ _ : Draws n, X (projectBirths ∅ 0) [] ∂draws n) = _
    rw [integral_const,probReal_univ,one_smul]
  | append_singleton ys i ih =>
    obtain ⟨hx,_,hno⟩ := List.nodup_append.mp hx
    have he : i ∉ ys := fun hy => hno _ hy _ (by simp) rfl
    obtain ⟨hal,hnext⟩ := aligned_end ha
    have htime := (nextTime_mem M hn hf hc hx he).2
    rw [schedule_snoc,← ih hx hal (onArrival_obs M (zeroed f) he (hnext ▸ htime) h)]
    rw [onArrival,← hnext]
    split
    next ht => exact fixed_sample hn hf c hx he ht X
    next ht =>
      have hl := aligned_lt hd ha (hnext ▸ lt_of_not_ge ht)
      have he' : i ∉ ys.toFinset := fun h => he (List.mem_toFinset.mp h)
      rw [fixed_entry hn hf hc hx he h,
        fixed_wait hn hf hc hx he hl (enter_obs M (zeroed f) he' htime h),aligned_previous hal]

end
end Secretary.General.Forecast.Rings
