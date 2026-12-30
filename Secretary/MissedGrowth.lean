import Secretary.MissedTest

/-! Delaying each missed owner and summing its contribution gives
the growth bound on the expected rank loss. -/
open Finset MeasureTheory SubmodularSecretary
namespace Secretary.Master.Posterior
open Payments Payments.Track Calendar Arrival Residual Coupling Probe Virtual
noncomputable section
variable {n : ℕ} (M : Constraint n) (f : Objective n)
variable (O : List (Fin n)) (z : ℝ)

def eta := mean M f (loss M f O z)

theorem sum_mean {α : Type} [Recorder n α] (g : Fin n → Measurement n α)
    (D : Items n) (t s : ℝ) :
    mean M f (∑ i ∈ D, g i) t s = ∑ i ∈ D, mean M f (g i) t s := by
  induction D using Finset.induction_on with
  | empty => simp [mean,given,Probe.read,avg,evalMark]
  | @insert i D hi ih => rw [sum_insert hi,sum_insert hi,mean_add,ih]

theorem early_compare (t s : ℝ) (hst : s ≤ t) :
    eta M f O z s s ≤ ∑ i, mean M f (early i (piece M f O z i)) t s := by
  let earlier : Measurement n (Snapshot M f O z) := fun r U _ => loss M f O z r U U
  have he : eta M f O z s s = mean M f earlier t s := rfl
  rw [he,← sum_mean]
  apply cross M f _ _ t s hst
  intro L U S _ _ hu
  let r : Snapshot M f O z := Recorder.save L
  simp only [Finset.sum_apply]
  change ((missedSet M f O z r U U).card : ℝ) ≤ _
  rw [← Late.flag_sum]
  apply sum_le_sum
  intro i _
  by_cases hi : i ∈ missedSet M f O z r U U
  · have h := (member M f O z r U U i hi).2.2
    have hh : i ∈ missedSet M f O z r U S := missed_mono M _ U S _ hu hi
    change Late.flag i _ ≤ early i (piece M f O z i) r U S
    simp [Late.flag,early,piece,h,hi,hh]
  · rw [Late.flag,ite_eq_right hi]
    unfold early
    split
    · exact Late.flag_nonneg ..
    · exact le_rfl

theorem later_sum (t s : ℝ) :
    (∑ i, mean M f (later i (piece M f O z i)) t s) = eta M f O z t s := by
  have he : (∑ i, later i (piece M f O z i)) = loss M f O z := by
    funext r U S
    simp only [Finset.sum_apply,loss]
    rw [← Late.flag_sum]
    apply sum_congr rfl
    intro i _
    by_cases hi : i ∈ S
    · exact ite_eq_left hi
    · have hx : i ∉ missedSet M f O z r U S :=
        fun h => hi (member M f O z r U S i h).2.2
      simp [later,Late.flag,hx,hi]
  rw [← sum_mean,he]
  rfl

theorem growth (hm : MonotoneObjective f) (hf : Submodular f) (t s : ℝ)
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) :
    t * eta M f O z s s ≤ s * eta M f O z t s := by
  refine (mul_le_mul_of_nonneg_left (early_compare M f O z t s hst) (hs.trans hst)).trans ?_
  rw [← later_sum M f O z t s,mul_sum,mul_sum]
  exact sum_le_sum fun i _ => comparison M f i _ (stable M f O z hm hf i) t s hs hst ht

end
end Secretary.Master.Posterior
