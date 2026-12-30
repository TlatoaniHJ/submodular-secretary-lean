import Secretary.RingReplay

/-! Born capped scores and the two sample estimates for the purchase process. -/
open Set MeasureTheory ProbabilityTheory
open scoped NNReal
namespace Secretary.General.Forecast.Rings
open Combination Enclosure.Program
noncomputable section

open Finset SubmodularSecretary
open scoped Classical
variable {n : ℕ} (M : Constraint n) (f : Objective n) (d : Fin n → ℝ)

def reward (s : ℝ) (z : Seeds n) := f (replay M f s z).2

def score (s : ℝ) (i : Fin n) (z : Seeds n) :=
  min (d i) (gain f (replay M f s z).2 i)

def G (s : ℝ) := ∫ z, reward M f s z ∂joint n

def V (s : ℝ) := G M f s + ∑ i, ∫ z, score M f d s i z ∂joint n

def deleted (s : ℝ) := ∑ i, ∫ z, score M f d s i (hide i z) ∂joint n

/-- Expected portion of V left after subtracting the deleted-run scores.
In the notation of the paper this is N + J. -/
def offset (s : ℝ) := V M f d s - deleted M f d s

def contribution (s y : ℝ) (i : Fin n) (z : Seeds n) :=
  if (z i).1 ≤ y then score M f d s i z else 0

theorem reward_int (s : ℝ) : Integrable (reward M f s) (joint n) :=
  finite_int f (replay_meas M f s).snd

theorem score_int (s : ℝ) (i : Fin n) : Integrable (score M f d s i) (joint n) :=
  finite_int (fun A => min (d i) (gain f A i)) (replay_meas M f s).snd

theorem deleted_int (s : ℝ) (i : Fin n) :
    Integrable (fun z => score M f d s i (hide i z)) (joint n) :=
  finite_int (fun A => min (d i) (gain f A i)) ((replay_meas M f s).snd.comp (hide_meas i))

theorem contribution_int (s y : ℝ) (i : Fin n) :
    Integrable (contribution M f d s y i) (joint n) := by
  have h : Measurable (fun z : Seeds n => z i) := measurable_pi_apply _
  exact (score_int M f d s i).indicator (measurableSet_le h.fst measurable_const)

variable {s y : ℝ}

theorem contribution_mean (hy : y ∈ Icc (0:ℝ) 1) (hs : horizon s ≤ y) (i : Fin n) :
    (∫ z, contribution M f d s y i z ∂joint n) =
      (∫ z, score M f d s i z ∂joint n) -
      (1-y) * ∫ z, score M f d s i (hide i z) ∂joint n := by
  have he (z : Seeds n) : score M f d s i z - contribution M f d s y i z =
      (born y)ᶜ.indicator (fun _ => (1:ℝ)) (z i) * score M f d s i (hide i z) := by
    by_cases h : (z i).1 ≤ y
    · simp [contribution,born,h]
    · simp [contribution,born,h,score,replay_hide M f (hs.trans_lt (lt_of_not_ge h))]
  have hh := separate i (born_meas y).compl (g:=fun z => score M f d s i (hide i z))
    (by intro z r; simp [hide])
  simp only [← he] at hh
  rw [integral_sub (score_int M f d s i) (contribution_int M f d s y i),
    measureReal_compl (born_meas y),probReal_univ,born_probability hy] at hh
  rw [← hh]
  ring

theorem born_identity (hy : y ∈ Icc (0:ℝ) 1) (hs : horizon s ≤ y) :
    G M f s + (∫ z, ∑ i, contribution M f d s y i z ∂joint n) =
      y * V M f d s + (1-y) * offset M f d s := by
  rw [integral_finsetSum _ (fun i _ => contribution_int M f d s y i)]
  simp only [contribution_mean M f d hy hs,Finset.sum_sub_distrib,← Finset.mul_sum,
    offset,V,deleted]
  ring

variable {f d} {O : Items n}

theorem sample_path (hf : Submodular f) (hd : Caps f O d) (hs : horizon s ≤ y)
    (z : Seeds n) :
    sample f d (draw O y s z) ≤ reward M f s z + ∑ i, contribution M f d s y i z := by
  apply (sample_bound hf hd.nonneg (replay_draw M f hs z O)).trans
  apply add_le_add (le_refl _)
  change (∑ i ∈ draw O y s z, score M f d s i z) ≤ _
  apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ (draw O y s z)) (f:=fun i => contribution M f d s y i z) ?_)
  · refine Finset.sum_le_sum fun i hi => ?_
    unfold contribution
    split
    · exact le_rfl
    next h =>
      have hi' := (mem_draw.mp hi).resolve_left (fun hh => h hh.2)
      exact min_le_of_left_le (hd.outside i hi'.1).le
  · intro i _ _
    unfold contribution score gain
    split
    · exact le_min (hd.nonneg i) (le_max_left _ _)
    exact le_rfl

theorem sample_estimate (hf : Submodular f) (hd : Caps f O d)
    (ht : s ∈ Icc start 1) (hs : horizon s ≤ y) (hy : y ≤ 1) :
    H f d O y (prob s) ≤ y * V M f d s + (1-y) * offset M f d s := by
  have hy' : y ∈ Icc (0:ℝ) 1 := ⟨start_lt.1.le.trans ((hor_range ht.1).1.trans hs),hy⟩
  have hi := integrable_finsetSum Finset.univ (fun i _ => contribution_int M f d s y i)
  rw [← sample_mean O hy' ht,← born_identity M f d hy' hs,G,
    ← integral_add (reward_int M f s) hi]
  exact integral_mono (finite_int _ (draw_meas O y s)) ((reward_int M f s).add hi)
    (sample_path M hf hd hs)

theorem samples (hf : Submodular f) (hd : Caps f O d) (ht : s ∈ Icc start 1) :
    H f d O 1 (prob s) ≤ V M f d s ∧
    H f d O (horizon s) (prob s) ≤
      horizon s * V M f d s + (1-horizon s) * offset M f d s := by
  have hh := (hor_range ht.1).2.le
  exact ⟨by simpa using sample_estimate M hf hd ht hh le_rfl,
    sample_estimate M hf hd ht le_rfl hh⟩

theorem G_le (ho : Best M f O) (s : ℝ) : G M f s ≤ f O := by
  have h (z : Seeds n) : reward M f s z ≤ f O := by
    obtain ⟨hq,_⟩ := replay_valid M f s z
    exact ho.2 _ (M.hereditary hq.1 hq.2)
  simpa [G] using integral_mono (reward_int M f s) (integrable_const (f O)) h

end
end Secretary.General.Forecast.Rings
