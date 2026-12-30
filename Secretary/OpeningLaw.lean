import Secretary.OpeningHeight

/-! Uniform survival after the first stop and the mean opening layer. -/
open Finset SubmodularSecretary MeasureTheory
namespace Secretary.RankStop
noncomputable section
open Profiles
variable {n : ℕ} (f : Objective n)

open scoped Classical
variable (O C : Items n) (e : Stop)

def openingSurvival : ℝ :=
  if protectedCore f O C e then 1 else remaining e 1

theorem openingSurvival_bounds : openingSurvival f O C e ∈ Set.Icc (0 : ℝ) 1 := by
  unfold openingSurvival
  split
  · exact ⟨zero_le_one,le_rfl⟩
  · exact remain_bounds e ⟨zero_le_one,le_rfl⟩

variable {Ω : Type} [Fintype Ω] (w : Ω → ℝ) (P : Ω → Items n)

theorem opening_survives (hw : ∀ ω, 0 ≤ w ω) (hc : ∀ ω, O ∩ P ω = C)
    (ht : ∀ i ∉ O, (∑ ω, if i ∈ P ω then w ω else 0) = e.time) :
    survives O (joint w (fun ω => firstGroup f e (P ω)) e.rank)
      (nextState f (fun _ => initial n) (fun ω => firstGroup f e (P ω)))
      (openingSurvival f O C e) := by
  unfold openingSurvival
  split
  next hp =>
    intro i hi
    rw [joint_seen f (fun _ => initial n) w (fun ω => firstGroup f e (P ω)) e.rank e.pos (fun _ => winners_card _ _ _) i]
    have hex (ω : Ω) : i ∉ firstGroup f e (P ω) := by
      have h : C ⊆ P ω := by rw [← hc ω]; exact inter_subset_right
      exact fun a => hi (opening_exclusion f h hp a)
    simp [proposed,initial,hex]
  next =>
    have eq : score f ∅ true = singles f := by ext; simp [score,singles]
    simpa [nominees,initial,eq,firstGroup] using
      survives_next f O w (fun _ => initial n) hw e P true (by simp [initial,Clean])
        (d := 1) (by simp [survives,initial]) ht

def firstLayer (z : ℝ) := ∑ ω, w ω * opening f e (P ω) z

theorem firstLayer_value (hn : Nonnegative f) (hw : ∀ ω, 0 ≤ w ω) :
    Integrable (firstLayer f e w P) volume ∧
    (∫ z, firstLayer f e w P z) ≤
      ∑ z, joint w (fun ω => firstGroup f e (P ω)) e.rank z *
        f (nextState f (fun _ => initial n) (fun ω => firstGroup f e (P ω)) z).bought := by
  have hi (ω : Ω) (_ : ω ∈ univ) :=
    (opening_value f e (P ω) hn).1.const_mul (w ω)
  unfold firstLayer
  refine ⟨integrable_finsetSum _ hi,?_⟩
  rw [integral_finsetSum _ hi,joint_value]
  apply sum_le_sum
  intro ω _
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (opening_value f e (P ω) hn).2 (hw ω)

end
end Secretary.RankStop
