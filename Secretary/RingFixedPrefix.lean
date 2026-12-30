import Secretary.RingRetime

/-! Projected history tests on the counted execution with a prescribed
vector of clocks. During the sample the refresh is idle. -/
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
variable (c : RaceRow n) (xs : List (Fin n)) (e : Fin n)

def orderedTimes := ((List.finRange n).map c).mergeSort (fun x y => decide (x ≤ y))

def nextTime := ((orderedTimes c).drop xs.length).headD 1

def atPrefix (X : StateTest n) (d : Draws n) :=
  X (projectBirths xs.toFinset (cacheAfter M f d xs).birth) (programLog M f d xs)

def atEntry (S : Items n) (e : Fin n) (t : ℝ) (X : StateTest n) : StateTest n :=
  fun b => X (projectBirths (insert e S) (Function.update b e t))

theorem entry_observes (S : Items n) (t : ℝ) {B : ℝ} {X : StateTest n} (h : Observes B X) :
    Observes B (atEntry S e t X) := by
  refine ⟨?_,fun _ _ => h.2 _ _⟩
  intro Ω _ b l hb hl
  exact h.1 ((project_meas _).comp (Master.History.update_meas hb e measurable_const)) hl

theorem atPrefix_int {B : ℝ} {X : StateTest n} (h : Observes B X) :
    Integrable (fun d => atPrefix M f xs X (retime c d)) (draws n) := by
  let := draws_probability n
  have hm : Measurable (atPrefix M f xs X) := programLog_meas M f xs
    (fun d => X (projectBirths xs.toFinset (cacheAfter M f d xs).birth))
    (fun _ hl => h.1 ((project_meas _).comp (cacheBirth_meas M f xs)) hl)
  exact Master.bounded (hm.comp (retime_meas c)) (fun _ => h.2 _ _)

theorem beforePurchase_fixed_int {B : ℝ} {X : StateTest n} (h : Observes B X) :
    Integrable (fun d => beforePurchase M f xs e X (retime c d)) (draws n) := by
  let := draws_probability n
  have hm : Measurable (beforePurchase M f xs e X) :=
    programLog_meas M f xs
      (fun d => X (projectBirths xs.toFinset (prefixBirth M f d xs e)))
      (fun l hl => h.1 ((project_meas _).comp (prefixBirth_meas M f xs e)) hl)
  exact Master.bounded (hm.comp (retime_meas c)) (fun _ => h.2 _ _)

variable {M f xs e}

theorem retime_clocks (hn : Nonnegative f) (hf : Submodular f) (d : Draws n)
    (hx : xs.Nodup) :
    (cacheAfter M f (retime c d) xs).clocks = (orderedTimes c).drop xs.length := by
  induction xs using List.reverseRecOn with
  | nil =>
    change (Arrival.init (clockTape c d.1) (f ∅)).clocks = _
    simp [Arrival.init,clockTape,orderedTimes]
  | append_singleton xs i ih =>
    have h := (List.nodup_append.mp hx).1
    rw [cache_clocks_snoc _ hn hf h,ih h,List.tail_drop,List.length_append,List.length_singleton]

theorem retime_time (hn : Nonnegative f) (hf : Submodular f) (d : Draws n)
    (hx : xs.Nodup) : prefixTime M f (retime c d) xs = nextTime c xs := by
  rw [prefixTime,retime_clocks c hn hf d hx,nextTime]

theorem sample_refresh (hn : Nonnegative f) (hf : Submodular f) {d : Draws n}
    (hd : TapeBounded d) (hx : xs.Nodup) (e : Fin n) (ht : prefixTime M f d xs ≤ start) :
    prefixBirth M f d xs e = (cacheAfter M f d xs).birth := by
  let m := cacheAfter M f d xs
  let t := prefixTime M f d xs
  have h₁ : prefixTime M f d xs ≤ freeze := ht.trans start_lt.2.1.le
  have h₂ : start ≤ m.previous := (execution_cacheTime M hn hf hd hx).started
  have h₃ : m.coins = d := (execution_tracks d hn hf (fun i => (hd (i,.inr 1)).2) hx).1
  have hearly (G : Items n) : early m e t G = m.birth := by
    funext i
    have hu := hd (e,.inl i)
    have hw : horizon t * m.coins.1 (e,.inl i) ≤ m.previous := by
      rw [h₃]
      exact (mul_le_mul_of_nonneg_right ((min_le_left _ _).trans ht) hu.1).trans
        ((mul_le_of_le_one_right start_lt.1.le hu.2).trans h₂)
    simp [early,hw.not_gt]
  simp only [prefixBirth,beforeTests,refreshed,Test.run_bind,ite_eq_right h₁.not_gt,Test.run]
  exact hearly _

theorem sample_prefix (hn : Nonnegative f) (hf : Submodular f) {d : Draws n}
    (hx : xs.Nodup) (he : e ∉ xs) (ht : prefixTime M f d xs ≤ start) (X : StateTest n) :
    atPrefix M f (xs ++ [e]) X d =
      atPrefix M f xs (atEntry xs.toFinset e (prefixTime M f d xs) X) d := by
  have hs := (prefix_decision (M:=M) hn hf d hx e).1
  change cacheAfter M f d (xs ++ [e]) = nextCache M f (cacheAfter M f d xs)
    xs.toFinset (outAfter M f d xs) e at hs
  obtain ⟨hseen,h⟩ := execution_sound M f hn hf d xs hx
  rw [hseen] at h
  have hp : e ∉ (cacheAfter M f d xs).purchases :=
    fun hy => he (List.mem_toFinset.mp (h.subset hy))
  have hl := programLog_snoc M f d xs e
  change programLog M f d (xs ++ [e]) = if e ∈ (cacheAfter M f d (xs ++ [e])).purchases then
    programLog M f d xs ++ [(prefixTime M f d xs,e)] else programLog M f d xs at hl
  unfold prefixTime at ht
  rw [hs] at hl
  simp only [nextCache,General.step,ite_eq_left ht,Test.run,General.save,
    Bool.false_eq_true,ite_false,ite_eq_right hp] at hl hs
  rw [atPrefix,hl,hs,atPrefix,atEntry,project_insert,
    show (xs ++ [e]).toFinset = insert e xs.toFinset by simp]
  rfl

theorem prefix_entry_change (hn : Nonnegative f) (hf : Submodular f) {d : Draws n}
    (hd : TapeBounded d) (hx : xs.Nodup) (he : e ∉ xs) (X : StateTest n) :
    atPrefix M f (xs ++ [e]) X d -
      beforePurchase M f xs e (atEntry xs.toFinset e (prefixTime M f d xs) X) d =
        actualChange M f xs e X d := by
  rw [actualChange]
  split
  · simp only [atPrefix,beforePurchase,atEntry,project_insert,
      show (xs ++ [e]).toFinset = insert e xs.toFinset by simp]
  next ht =>
    rw [sample_prefix hn hf hx he (le_of_not_gt ht),beforePurchase,
      sample_refresh hn hf hd hx e (le_of_not_gt ht),atPrefix,sub_self]

end
end Secretary.General.Forecast.Rings
