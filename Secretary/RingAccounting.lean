import Secretary.RingPrefix

/-! Accounting for the part of each positive purchase above its cap. -/
open Set MeasureTheory ProbabilityTheory
open scoped NNReal
namespace Secretary.General.Forecast.Rings
open Combination Enclosure.Program
noncomputable section

open Finset SubmodularSecretary
variable {n : ℕ} (M : Constraint n) (f : Objective n) (d : Fin n → ℝ)

def remaining (A : Items n) := ∑ i, min (d i) (gain f A i)

def extra (q q' : State n) (i : Fin n) := max 0 (f q'.2 - f q.2 - d i)

def accumulated (z : Seeds n) : State n → List (Slot n) → ℝ
  | _,[] => 0
  | q,a::l =>
    let q' := step M f z q a
    extra f d q q' a.1 + accumulated z q' l

def excess (s : ℝ) (z : Seeds n) := accumulated M f d z (∅,∅) (schedule s z)

def N (s : ℝ) := ∫ z, excess M f d s z ∂joint n

theorem accumulated_meas (q : State n) (l : List (Slot n)) :
    Measurable (fun z => accumulated M f d z q l) := by
  induction l generalizing q with
  | nil => exact measurable_const
  | cons a l ih =>
    have hp : Measurable (fun z : Seeds n => step M f z q a) :=
      (measurable_of_countable fun S => purchase M f S a.1 q).comp (shown_meas (time_meas a))
    exact ((measurable_of_countable (fun r => extra f d q r a.1)).comp hp).add
      (along (f:=fun z r => accumulated M f d z r l) hp ih)

theorem excess_meas (s : ℝ) : Measurable (excess M f d s) :=
  along (f:=fun z l => accumulated M f d z (∅,∅) l) (schedule_meas s) (accumulated_meas M f d _)

variable {f d} {O : Items n}

theorem remaining_drop (hf : Submodular f) (hd : ∀ i, 0 ≤ d i) (A : Items n) (i : Fin n) :
    remaining f d (insert i A) + min (d i) (gain f A i) ≤ remaining f d A := by
  let w := fun B j => min (d j) (gain f B j)
  have he : w (insert i A) i = 0 := by
    simp [w,gain,min_eq_right (hd i)]
  have h : ∑ j ∈ Finset.univ.erase i, w (insert i A) j ≤
      ∑ j ∈ Finset.univ.erase i, w A j :=
    Finset.sum_le_sum fun j _ => min_le_min le_rfl
      (max_le (le_max_left _ _) (gain_le hf (subset_insert i A) j))
  change (∑ j, w (insert i A) j) + w A i ≤ ∑ j, w A j
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),he,add_zero,
    ← Finset.sum_erase_add _ (w A) (Finset.mem_univ i)]
  exact add_le_add h le_rfl

theorem step_account (hf : Submodular f) (hd : ∀ i, 0 ≤ d i)
    (z : Seeds n) (q : State n) (a : Slot n) :
    let r := step M f z q a
    f r.2 + remaining f d r.2 ≤ f q.2 + remaining f d q.2 + extra f d q r a.1 := by
  dsimp only [step,purchase,extra]
  split
  · dsimp
    split
    next h =>
      have hm := remaining_drop hf hd q.2 a.1
      rw [gain,max_eq_right (sub_nonneg.mpr h.le)] at hm
      rcases le_total (d a.1) (f (insert a.1 q.2) - f q.2) with h'|h'
      · rw [min_eq_left h'] at hm
        linarith only [hm,le_max_right (0:ℝ) (f (insert a.1 q.2) - f q.2 - d a.1)]
      · rw [min_eq_right h'] at hm
        linarith only [hm,le_max_left (0:ℝ) (f (insert a.1 q.2) - f q.2 - d a.1)]
    exact le_add_of_nonneg_right (le_max_left _ _)
  exact le_add_of_nonneg_right (le_max_left _ _)

theorem fold_account (hf : Submodular f) (hd : ∀ i, 0 ≤ d i)
    (z : Seeds n) (q : State n) (l : List (Slot n)) :
    let r := l.foldl (step M f z) q
    let v := accumulated M f d z q l
    0 ≤ v ∧ v ≤ f r.2 - f q.2 ∧
    f r.2 + remaining f d r.2 ≤ f q.2 + remaining f d q.2 + v := by
  induction l generalizing q with
  | nil => simp [accumulated]
  | cons a l ih =>
    let r := step M f z q a
    obtain ⟨hn,he,hc⟩ := ih r
    have ha := step_account M hf hd z q a
    have hm : extra f d q r a.1 ≤ f r.2 - f q.2 :=
      max_le (sub_nonneg.mpr (step_grows z M f a q).2) (sub_le_self _ (hd _))
    dsimp only [accumulated,List.foldl_cons]
    refine ⟨add_nonneg (le_max_left _ _) hn,?_,?_⟩
    · dsimp only [r] at he hm
      linarith only [he,hm]
    · dsimp only [r] at hc
      linarith only [ha,hc]

theorem remaining_bound (hd : Caps f O d) (A : Items n) : remaining f d A ≤ f O := by
  apply le_trans (Finset.sum_le_sum (s:=Finset.univ) fun i _ => min_le_left (d i) (gain f A i))
  rw [← hd.shares.total]
  exact (Finset.sum_subset (Finset.subset_univ O) (fun i _ hi => hd.outside i hi)).symm.le

theorem account (hn : Normalized f) (hf : Submodular f) (hd : Caps f O d)
    (s : ℝ) (z : Seeds n) :
    0 ≤ excess M f d s z ∧ excess M f d s z ≤ reward M f s z ∧
    reward M f s z + ∑ i, score M f d s i z ≤ f O + excess M f d s z := by
  have h := fold_account M hf hd.nonneg z (∅,∅) (schedule s z)
  simp only [show f ∅ = 0 from hn,sub_zero,zero_add] at h
  exact ⟨h.1,h.2.1,h.2.2.trans (add_le_add (remaining_bound hd ∅) le_rfl)⟩

theorem excess_int (hn : Normalized f) (hf : Submodular f) (hd : Caps f O d)
    (s : ℝ) : Integrable (excess M f d s) (joint n) := by
  refine (reward_int M f s).mono' (excess_meas M f d s).aestronglyMeasurable ?_
  filter_upwards with z
  obtain ⟨h,h',_⟩ := account M hn hf hd s z
  rwa [Real.norm_of_nonneg h]

theorem V_bound (hn : Normalized f) (hf : Submodular f) (hd : Caps f O d) (s : ℝ) :
    V M f d s ≤ f O + N M f d s := by
  have hi := excess_int M hn hf hd s
  have hs := integrable_finsetSum Finset.univ fun i _ => score_int M f d s i
  have h := integral_mono ((reward_int M f s).add hs) ((integrable_const (f O)).add hi)
    (fun z => (account M hn hf hd s z).2.2)
  simp only [Pi.add_apply] at h
  rw [integral_add (reward_int M f s) hs,integral_finsetSum _ (fun i _ => score_int M f d s i),
    integral_add (integrable_const (f O)) hi,integral_const,probReal_univ,one_smul] at h
  exact h

end
end Secretary.General.Forecast.Rings
