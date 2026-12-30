import Secretary.StopMachineRun

/-! All coin expectations are integrable on the original input,
including objectives with no sign or submodularity assumptions. -/
open Finset SubmodularSecretary MeasureTheory
namespace Secretary.RankStop
noncomputable section
open Profiles
variable {n k : ℕ}
open Calendar (visible)
open Residual (birthLaw unitBirth)


variable (p : Plan k) (f : Objective n) (S : Items n) (r : Purchases n) (x : Fin n)
open GeneralEveryK

variable (l : List (Fin n))

def playValue (z : Fin n → ℝ) := f (play p f z l S r).toFinset

theorem play_cons (z : Fin n → ℝ) :
    playValue p f S r (x :: l) z =
      if takeNow p f S r x z then playValue p f (insert x S) (x :: r) l z
      else playValue p f (insert x S) r l z := by
  unfold playValue
  rw [play,extend]
  split <;> rfl

theorem play_meas : Measurable (playValue p f S r l) := by
  induction l generalizing S r with
  | nil => exact measurable_const (a := f r.toFinset)
  | cons i l ih =>
    have hm : MeasurableSet {z | takeNow p f S r i z} :=
      (MeasurableSet.const _).inter (measurableSet_le (measurable_pi_apply _) measurable_const)
    rw [show playValue p f S r (i :: l) = _ from funext (play_cons p f S r i l)]
    exact Measurable.ite hm (ih _ _) (ih _ _)

theorem play_int : Integrable (playValue p f S r l) (birthLaw n) := by
  obtain ⟨C,hC⟩ := (Set.finite_range fun A => ‖f A‖).bddAbove
  exact Integrable.of_bound (play_meas p f S r l).aestronglyMeasurable C
    (Filter.Eventually.of_forall fun _ => hC ⟨_,rfl⟩)

theorem play_irrelevant (hx : x ∉ l) (z : Fin n → ℝ) (a : ℝ) :
    playValue p f S r l (Function.update z x a) = playValue p f S r l z := by
  induction l generalizing S r with
  | nil => rfl
  | cons i l ih =>
    have hne : i ≠ x := fun he => hx (by simp [he])
    have hl : x ∉ l := fun h => hx (by simp [h])
    rw [play_cons,play_cons]
    simp only [takeNow,Function.update_of_ne hne,ih _ _ hl]

theorem tree_admissible : Admissible (birthLaw n) (treePolicy p n).compile k := by
  intro f π
  simp only [fun z => (machine_perm p f z π).1]
  exact play_int p f ∅ [] _

end
end Secretary.RankStop
