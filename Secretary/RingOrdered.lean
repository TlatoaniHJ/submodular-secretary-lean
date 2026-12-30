import Secretary.RingFuture

/-! Ordered envelope increments and the expected shortfall from the
capped scores at any current time and later sampling horizon. -/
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

def earlierSet (J : Items n) (i : Fin n) := J.filter (· < i)

def ordered (F : Objective n) (J : Items n) (i : Fin n) :=
  if i ∈ J then F (insert i (earlierSet J i)) - F (earlierSet J i) else 0

theorem ordered_sum (F : Objective n) (J : Items n) :
    ∑ i, ordered F J i = F J - F ∅ := by
  induction J using Finset.induction_on_max with
  | empty => simp [ordered]
  | insert i J h ih =>
    have hn : i ∉ J := fun hi => lt_irrefl _ (h _ hi)
    have he : earlierSet (insert i J) i = J := by
      ext j
      simp only [earlierSet,Finset.mem_filter,Finset.mem_insert]
      exact ⟨fun p => p.1.resolve_left p.2.ne,fun hj => ⟨Or.inr hj,h j hj⟩⟩
    have hh (j : Fin n) : ordered F (insert i J) j =
        ordered F J j + if j = i then F (insert i J) - F J else 0 := by
      by_cases hj : j = i
      · subst j
        simp [ordered,hn,he]
      by_cases hk : j ∈ J
      · have he' : earlierSet (insert i J) j = earlierSet J j := by
          simp [earlierSet,Finset.filter_insert,(h j hk).not_gt]
        simp [ordered,hk,hj,he']
      simp [ordered,hk,hj]
    simp_rw [hh]
    rw [Finset.sum_add_distrib,ih]
    simp

variable (O : Items n) (d : Fin n → ℝ)

def orderedWeight (U A : Items n) :=
  ordered (Forecast.capped f d (O ∪ U) A) (O \ A)

variable {f O d}

theorem ordered_range (hf : Submodular f) (hd : Caps f O d) (U A : Items n) (i : Fin n) :
    orderedWeight f O d U A i ∈ Icc (0:ℝ) (min (d i) (gain f A i)) := by
  unfold orderedWeight ordered
  split
  next hi =>
    exact ⟨sub_nonneg.mpr (capped_mono hd.nonneg f _ _ (Finset.subset_insert i _)),
      capped_marginal hf hd.nonneg A
        (Finset.mem_union_left _ (Finset.mem_sdiff.mp hi).1) (by simp [earlierSet])⟩
  exact ⟨le_rfl,le_min (hd.nonneg i) (le_max_left _ _)⟩

variable (f O d)

def orderedAt (s t : ℝ) (z : Seeds n) :=
  orderedWeight f O d (options O s t z) (replay M f s z).2

def shortfall (s t : ℝ) (z : Seeds n) :=
  ∑ i, (score M f d s i z - orderedAt M f O d s t z i)

theorem orderedAt_int (s t : ℝ) (i : Fin n) :
    Integrable (fun z => orderedAt M f O d s t z i) (joint n) :=
  finite_int (a:=fun z => (options O s t z,(replay M f s z).2))
    (fun p : Items n × Items n => orderedWeight f O d p.1 p.2 i)
    ((options_meas O s t).prodMk (replay_meas M f s).snd)

theorem shortfall_int (s t : ℝ) : Integrable (shortfall M f O d s t) (joint n) :=
  integrable_finsetSum _ fun i _ => (score_int M f d s i).sub' (orderedAt_int M f O d s t i)

theorem orderedAt_sum (s t : ℝ) (z : Seeds n) :
    ∑ i, orderedAt M f O d s t z i = envelope M f O d s t z -
      Forecast.capped f d (options O s t z) (replay M f s z).2 ∅ := by
  have he : O ∪ options O s t z = options O s t z :=
    Finset.union_eq_right.mpr Finset.subset_union_left
  unfold orderedAt orderedWeight
  rw [ordered_sum,he]
  rfl

theorem shortfall_path (s t : ℝ) (z : Seeds n) :
    shortfall M f O d s t z + envelope M f O d s t z ≤
      reward M f s z + ∑ i, score M f d s i z := by
  rw [shortfall,Finset.sum_sub_distrib,orderedAt_sum,reward]
  linarith only [empty_le f d (options O s t z) (replay M f s z).2]

variable {f O d}

theorem shortfall_nonneg (hf : Submodular f) (hd : Caps f O d) (s t : ℝ) (z : Seeds n) :
    0 ≤ shortfall M f O d s t z :=
  Finset.sum_nonneg fun i _ => sub_nonneg.mpr (ordered_range hf hd _ _ i).2

theorem shortfall_bound (hn : Normalized f) (hp : Nonnegative f) (hf : Submodular f)
    (hd : Caps f O d) {s t : ℝ} (hs : start ≤ s) (h : s ≤ t) (ht : t ≤ 1) :
    (∫ z, shortfall M f O d s t z ∂joint n) ≤ V M f d s - (1 - prob t) * f O := by
  have hi := shortfall_int M f O d s t
  have hj := envelope_int M f O d s t
  have hk := integrable_finsetSum Finset.univ (fun i _ => score_int M f d s i)
  have he := integral_mono (hi.fun_add hj) ((reward_int M f s).fun_add hk)
    (shortfall_path M f O d s t)
  rw [integral_add hi hj,integral_add (reward_int M f s) hk,
    integral_finsetSum _ (fun i _ => score_int M f d s i)] at he
  exact le_sub_iff_add_le.mpr
    ((add_le_add_right (scalar_lower hn hp hf hd (hs.trans h) (full_envelope M hd hs h ht)) _).trans he)

end
end Secretary.General.Forecast.Rings
