import Secretary.RingView

/-! A pathwise representation of the correction J. -/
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
variable (d : Fin n → ℝ)

def J (t : ℝ) := offset M f d t - N M f d t

def ledger (z : Seeds n) (l : List (Slot n)) :=
  f (runList M f (marks z l)).2 - (∑ x, gap M f d (marks z l) x) -
    accumulated M f d z (∅,∅) (l.filter (keep z z))

variable {f d}

theorem ledger_step (hf : Submodular f) (hd : ∀ x, 0 ≤ d x)
    (z : Seeds n) (l : List (Slot n)) (a : Slot n)
    (hl : (l ++ [a]).Pairwise (earlier z)) :
    ledger M f d z l ≤ ledger M f d z (l ++ [a]) := by
  have hg := growing_marks z _ hl
  have he : marks z (l ++ [a]) = marks z l ++ [(shown z (time z a),a.1)] :=
    List.map_append
  rw [he] at hg
  have hu := total_gap_step M hf hd hg
  have hr : (l.filter (keep z z)).foldl (step M f z) (∅,∅) = runList M f (marks z l) :=
    (run_view M f (agrees_self z) l).symm
  rw [ledger,ledger,he,List.filter_append,split_extra,hr]
  by_cases ha : keep z z a = true
  · have hm : a.1 ∈ shown z (time z a) := of_decide_eq_true ha
    simp only [run_snoc,serve,hm,↓reduceIte,List.filter_cons,ha,List.filter_nil,
      accumulated,step,add_zero] at hu ⊢
    linarith only [hu]
  have hn : a.1 ∉ shown z (time z a) := fun h => ha (decide_eq_true h)
  simp only [run_snoc,serve,hn,Bool.false_eq_true,↓reduceIte,List.filter_cons,ha,List.filter_nil,
    accumulated,extra,sub_self,max_eq_left (sub_nonpos.mpr (hd a.1)),add_zero,sub_zero] at hu ⊢
  linarith only [hu]

theorem ledger_mono (hf : Submodular f) (hd : ∀ x, 0 ≤ d x) (z : Seeds n) :
    Monotone (fun s => ledger M f d z (plan s z)) := by
  intro s t hst
  obtain ⟨r,hr⟩ := plan_prefix z hst
  have ho := plan_order t z
  dsimp only
  rw [← hr] at ho ⊢
  clear hr
  induction r using List.reverseRecOn with
  | nil => simp
  | append_singleton r a ih =>
    rw [← List.append_assoc] at ho ⊢
    exact (ih (List.pairwise_append.mp ho).1).trans (ledger_step M hf hd _ _ _ ho)

variable (f d)

def difference (s : ℝ) (z : Seeds n) := ∑ x, gap M f d (record s z) x

theorem ledger_value {z : Seeds n} (hz : Fresh z) (s : ℝ) :
    ledger M f d z (plan s z) = reward M f s z - difference M f d s z - excess M f d s z := by
  rw [ledger,schedule_filter hz (agrees_self z),reward,← replay_record M f hz]
  rfl

theorem gap_int (x : Fin n) (s : ℝ) :
    Integrable (fun z => gap M f d (record s z) x) (joint n) := by
  have hl := record_meas (n:=n) s
  exact (finite_int (fun q => capped f d q x)
    ((measurable_of_countable (shadow M f x)).comp hl)).sub
      (finite_int (fun q => capped f d q x)
        ((measurable_of_countable (runList M f)).comp hl))

theorem difference_int (s : ℝ) : Integrable (difference M f d s) (joint n) :=
  integrable_finsetSum _ fun x _ => gap_int M f d x s

theorem gap_mean (hd : ∀ i, 0 ≤ d i) (s : ℝ) (x : Fin n) :
    (∫ z, gap M f d (record s z) x ∂joint n) =
      (∫ z, score M f d s x (hide x z) ∂joint n) - ∫ z, score M f d s x z ∂joint n := by
  have hl := record_meas (n:=n) s
  unfold gap
  refine (integral_sub (finite_int (fun q => capped f d q x)
      ((measurable_of_countable (shadow M f x)).comp hl))
    (finite_int (fun q => capped f d q x)
      ((measurable_of_countable (runList M f)).comp hl))).trans ?_
  congr 1
  · exact shadow_mean M f x s (g:=fun _ q => capped f d q x)
      (fun _ => measurable_const) (fun _ _ => rfl) (fun _ _ => le_min (hd x) (le_max_left _ _))
  · exact integral_congr_ae (fresh.mono fun z hz =>
      congrArg (fun q => capped f d q x) (replay_record M f hz s))

theorem J_formula (hd : ∀ i, 0 ≤ d i) (s : ℝ) :
    J M f d s = G M f s - (∫ z, difference M f d s z ∂joint n) - N M f d s := by
  unfold difference
  rw [integral_finsetSum _ (fun x _ => gap_int M f d x s)]
  simp_rw [gap_mean M f d hd s]
  rw [Finset.sum_sub_distrib,J,offset,V,deleted]
  ring

theorem J_upper (hf : Submodular f) (hd : ∀ i, 0 ≤ d i) (s : ℝ) :
    J M f d s ≤ G M f s - N M f d s := by
  rw [J_formula M f d hd s]
  gcongr
  exact sub_le_self _ (integral_nonneg fun z =>
    Finset.sum_nonneg fun x _ => gap_nonneg M hf hd
      (growing_marks z _ (plan_order s z)) x)

theorem J_integral {O : Items n} (hn : Normalized f) (hf : Submodular f) (hd : Caps f O d)
    (s : ℝ) :
    J M f d s = ∫ z, reward M f s z - difference M f d s z - excess M f d s z ∂joint n := by
  have hi : Integrable (fun z => reward M f s z - difference M f d s z) (joint n) :=
    (reward_int M f s).sub (difference_int M f d s)
  rw [integral_sub hi
    (excess_int M hn hf hd s),integral_sub (reward_int M f s) (difference_int M f d s)]
  exact J_formula M f d hd.nonneg s

theorem J_mono {O : Items n} (hn : Normalized f) (hf : Submodular f) (hd : Caps f O d) :
    Monotone (J M f d) := by
  intro s t hst
  have hi (u : ℝ) := ((reward_int M f u).sub (difference_int M f d u)).sub
    (excess_int M hn hf hd u)
  rw [J_integral M f d hn hf hd,J_integral M f d hn hf hd]
  apply integral_mono_ae (hi _) (hi _)
  filter_upwards [fresh] with z hz
  change reward M f s z - difference M f d s z - excess M f d s z ≤
    reward M f t z - difference M f d t z - excess M f d t z
  rw [← ledger_value M f d hz,← ledger_value M f d hz]
  exact ledger_mono M hf hd.nonneg z hst

end
end Secretary.General.Forecast.Rings
