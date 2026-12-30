import Secretary.RingHiddenBound

/-! A residual marginal ignores its own birth variable. All other
birth times may affect the sample probabilities. -/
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

variable (O : Items n) (d : Fin n → ℝ) (u s t r : ℝ) (c i : Fin n)

def pinTest (z : Seeds n) (q : State n) :=
  if c ∈ choices M f (shown z s) q then
    gapCost f O d (options O s t z) q.2 c (thinProb s u r ∘ z) i
  else 0

def pinRead (z : Seeds n) := pinTest M f O d u s t r c i z (replay M f s z)

theorem pinTest_meas {a : Seeds n → Seeds n} {b : Seeds n → State n}
    (ha : Measurable a) (hb : Measurable b) :
    Measurable (fun z => pinTest M f O d u s t r c i (a z) (b z)) := by
  have hv := (shown_meas (t:=fun _ => s) measurable_const).comp ha
  have hc : MeasurableSet {z | c ∈ choices M f (shown (a z) s) (b z)} :=
    (hv.prodMk hb) (Set.to_countable {x : Items n × State n | c ∈ choices M f x.1 x.2}).measurableSet
  have hp : Measurable (fun z => thinProb s u r ∘ a z) :=
    by simpa only [Function.comp_def] using
      (earlyProb_meas u r).comp (ha.prodMk (measurable_const (a:=s)))
  unfold pinTest
  apply Measurable.ite hc _ measurable_const
  simpa only [Function.comp_def] using
    (gapCost_meas f O d c i).comp ((((options_meas O s t).comp ha).prodMk hb.snd).prodMk hp)

variable {f O d u s r i}

theorem pinTest_range (hf : Submodular f) (hd : Caps f O d) (hu : start ≤ u)
    (hs : start ≤ s) (hr : r ∈ Icc (0:ℝ) 1) (hi : i ∈ O) (z : Seeds n) (q : State n) :
    pinTest M f O d u s t r c i z q ∈ Icc 0 (d i) := by
  have hp : ∀ j, (thinProb s u r ∘ z) j ∈ Icc (0:ℝ) 1 :=
    fun j => thinProb_range hs hu hr (z j)
  unfold pinTest
  split
  · exact ⟨gapCost_nonneg _ _ c hf hd hp i,(gapCost_le _ _ c hf hd hp hi).trans (min_le_left _ _)⟩
  exact ⟨le_rfl,hd.nonneg _⟩

theorem pinTest_int (hf : Submodular f) (hd : Caps f O d) (hu : start ≤ u)
    (hs : start ≤ s) (hr : r ∈ Icc (0:ℝ) 1) (hi : i ∈ O)
    {a : Seeds n → Seeds n} {b : Seeds n → State n} (ha : Measurable a) (hb : Measurable b) :
    Integrable (fun z => pinTest M f O d u s t r c i (a z) (b z)) (joint n) := by
  apply Integrable.of_bound (pinTest_meas M f O d u s t r c i ha hb).aestronglyMeasurable (d i)
  filter_upwards with z
  have h := pinTest_range M t c hf hd hu hs hr hi (a z) (b z)
  rw [Real.norm_of_nonneg h.1]
  exact h.2

theorem pinTest_hide (f : Objective n) (d : Fin n → ℝ) (u s r : ℝ) (hi : i ∈ O)
    (z : Seeds n) (q : State n) :
    pinTest M f O d u s t r c i (hide i z) q =
      if c ∈ choices M f ((shown z s).erase i) q then
        gapCost f O d (options O s t z) q.2 c (thinProb s u r ∘ z) i
      else 0 := by
  rw [pinTest,shown_hide,hide,options_update O hi]
  split
  · unfold gapCost
    exact congrArg Neg.neg (coinMean_update (coinDiff_free _ i)
      (fun j hj => by simp [Function.update_of_ne hj]) _ _)
  rfl

theorem pinTest_shadow (hf : Submodular f) (hd : Caps f O d) (hu : start ≤ u)
    (hs : start ≤ s) (hr : r ∈ Icc (0:ℝ) 1) (hi : i ∈ O) :
    (∫ z, pinTest M f O d u s t r c i (hide i z) (shadow M f i (record s z)) ∂joint n) =
      ∫ z, pinRead M f O d u s t r c i (hide i z) ∂joint n := by
  refine (adaptive_integral_through (reassign_adaptive M f i) s
    (g:=fun z l => pinTest M f O d u s t r c i (hide i z) (runList M f (omitLabel i l)))
    (fun _ => pinTest_meas M f O d u s t r c i (hide_meas i) measurable_const) ?_
    (fun _ _ => (pinTest_range M t c hf hd hu hs hr hi _ _).1)).trans ?_
  · intro z a ha h
    have he : shown (remove a.1 a.2 z) s = shown z s := by
      ext j
      rw [shown_mem,shown_mem,remove_birth]
    simp only [pinTest_hide M t c f d u s r hi,he,options_remove O t ha h,
      Function.comp_def,thinProb,remove_birth]
  exact integral_congr_ae (fresh.mono fun z hz =>
    congrArg (pinTest M f O d u s t r c i (hide i z)) (replay_omit M f hz s i))

theorem pinRead_hidden (hf : Submodular f) (hd : Caps f O d) (hu : start ≤ u)
    (hs : start ≤ s) (hr : r ∈ Icc (0:ℝ) 1) (hi : i ∈ O) (hne : c ≠ i) :
    HiddenBound i s (pinRead M f O d u s t r c i) := by
  have hi' : Integrable (pinRead M f O d u s t r c i) (joint n) :=
    pinTest_int M t c hf hd hu hs hr hi (a:=id) measurable_id (replay_meas M f s)
  refine ⟨hi',?_,?_⟩
  · intro z hx
    rw [pinRead,pinTest_hide M t c f d u s r hi,replay_hide M f (lt_of_not_ge (mt shown_mem.mpr hx)),
      Finset.erase_eq_of_notMem hx]
    rfl
  rw [← pinTest_shadow M t c hf hd hu hs hr hi]
  refine integral_mono_ae hi' (pinTest_int M t c hf hd hu hs hr hi (hide_meas i)
    ((measurable_of_countable (shadow M f i)).comp (record_meas s))) ?_
  filter_upwards [fresh] with z hz
  by_cases hx : i ∈ (runList M f (record s z)).1
  · have h₀ := pinTest_range M t c hf hd hu hs hr hi (hide i z) (shadow M f i (record s z))
    refine le_trans ?_ h₀.1
    rw [pinRead,← replay_record M f hz,pinTest]
    split
    · exact (gapCost_le _ _ c hf hd (p:=thinProb s u r ∘ z)
        (fun j => thinProb_range hs hu hr (z j)) hi).trans
        ((min_le_right _ _).trans_eq (spent M hf _ i hx))
    exact le_rfl
  have hg : Growing (record s z) := growing_marks z _ (plan_order s z)
  rw [sync M f hg i hx,replay_record M f hz]
  rw [replay_record M f hz] at hx
  have hv := replay_valid M f s z
  by_cases hc : c ∈ choices M f (shown z s) (replay M f s z)
  · rw [pinRead,pinTest_hide M t c f d u s r hi,ite_eq_left (choice_erase M f hv.1 hv.2 hx hne hc),
      pinTest,ite_eq_left hc]
  rw [pinRead,pinTest,ite_eq_right hc]
  exact (pinTest_range M t c hf hd hu hs hr hi _ _).1

end
end Secretary.General.Forecast.Rings
