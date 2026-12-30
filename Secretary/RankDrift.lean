import Secretary.ProbeLinear
import Secretary.ProbeIdentity
import Secretary.RankCalculus

/-! First-step cancellation for the sampled rank. The contraction cost
summed over nominees is bounded by the rank itself, which cancels the
derivative of the integrating factor s. -/
open Finset MeasureTheory ProbabilityTheory SubmodularSecretary
namespace Secretary.Master.Probe
open Calendar Payments Residual Coupling Arrival
noncomputable section
variable {n : ℕ} (M : Constraint n) (f : Objective n)
variable (V z : ℝ) (D : Items n)

def sample : Value n := fun A S => rank M A S D f V z

def damage : Probe n := fun A U S =>
  ∑ i ∈ roster M f A U, (secondLoss M f V z A S D i : ℝ)

theorem split_drift (hm : MonotoneObjective f) (hf : Submodular f)
    (A U S : Items n) (ha : A ⊆ U) (hi : M.indep A = true) :
    drift M f (sample M f V z D) A U S + damage M f V z D A U S =
      -(↑(blocked M f V z A S D U).card : ℝ) := by
  unfold drift sample damage blocked
  simp only [accepted_items,next_items]
  rw [← sum_add_distrib,← sum_boole,← sum_neg_distrib]
  apply sum_congr rfl
  intro i hi'
  obtain ⟨hu,hI⟩ := chosen M f A U ha hi (show ring (roster M f A U) i = some i by
    simp [ring,hi'])
  have he := congrArg Nat.cast (α := ℕ) (β := ℝ)
    (rank_change M f V z A S D hm hf i (mem_sdiff.mp hu).2 hI)
  push_cast at he
  rw [he]
  ring

theorem first_step (hm : MonotoneObjective f) (hf : Submodular f) (t s : ℝ) :
    0 ≤ mean M f (lift (sample M f V z D)) t s +
      mean M f (drift M f (sample M f V z D)) t s + mean M f (damage M f V z D) t s := by
  rw [← mean_add,← mean_add,← mean_zero M f t s]
  apply mean_le
  intro A U S ha hi
  simp only [Pi.zero_apply,Pi.add_apply,add_assoc]
  rw [split_drift M f V z D hm hf A U S ha hi,← sub_eq_add_neg,sub_nonneg]
  exact Nat.cast_le.mpr (contraction_bound M f V z A S D U ha hi)

theorem integrated (hn : 0 < n) (hm : MonotoneObjective f) (hf : Submodular f)
    (t : ℝ) (ht : t ∈ Set.Icc cutoff 1) :
    cutoff * (∫ b, (rank M ∅ (visible b t) D f V z : ℝ) ∂birthLaw n) ≤
      t * mean M f (lift (sample M f V z D)) t t +
        ∫ s in cutoff..t, mean M f (damage M f V z D) t s := by
  have hu : Set.uIcc cutoff t ⊆ Set.uIcc cutoff 1 := by
    rw [Set.uIcc_of_le ht.1,Set.uIcc_of_le cutoff_bounds.2]
    exact Set.Icc_subset_Icc_right ht.2
  apply rank_calculus cutoff_bounds.1 ht.1 (R := mean M f (lift (sample M f V z D)) t)
    ((divided M f (drift M f (sample M f V z D)) t).mono_set hu)
    (interval M f (damage M f V z D) (measurable_const (a := t)) measurable_id)
  · intro s hs
    exact drift_identity M f t s (sample M f V z D) hn ⟨hs.1,hs.2.trans ht.2⟩
  · exact fun s _ => first_step M f V z D hm hf t s

end
end Secretary.Master.Probe
