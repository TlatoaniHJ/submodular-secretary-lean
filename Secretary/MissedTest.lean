import Secretary.Missed
import Secretary.OwnerDelay
import Secretary.Allocation

/-! A missed owner contributes a nonnegative unit supported on
unpurchased owners. Its birth cannot affect the exterior basis
while the purchase log stays fixed. -/
open Finset MeasureTheory SubmodularSecretary
namespace Secretary.Master.Posterior
open Payments Payments.Track Calendar Arrival Residual Coupling Probe Virtual
noncomputable section
variable {n : ℕ} (M : Constraint n) (f : Objective n)
variable (O : List (Fin n)) (z : ℝ)

def missedSet (r : Snapshot M f O z) (U S : Items n) :=
  missed M r.data S (basis M f (f O.toFinset) z O r.data U)

def piece (i : Fin n) : Measurement n (Snapshot M f O z) :=
  fun r U S => Late.flag i (missedSet M f O z r U S)

def loss : Measurement n (Snapshot M f O z) :=
  fun r U S => ((missedSet M f O z r U S).card : ℝ)

theorem member (r : Snapshot M f O z) (U S : Items n) (i : Fin n)
    (hi : i ∈ missedSet M f O z r U S) :
    i ∈ r.data.P ∧ i ∉ r.data.A ∧ i ∈ S := by
  obtain ⟨hx,hs⟩ := mem_inter.mp (mem_sdiff.mp hi).1
  exact ⟨(mem_sdiff.mp hx).1,(mem_sdiff.mp hx).2,hs⟩

theorem stable (hm : MonotoneObjective f) (hf : Submodular f) (i : Fin n) :
    Stable M i (piece M f O z i) := by
  let V := f O.toFinset
  refine ⟨fun _ _ _ => Late.flag_nonneg ..,?_,?_⟩
  · intro L U S hi
    apply ite_eq_right
    intro hx
    have h := (member M f O z (Recorder.save L) U S i hx).2.1
    exact h (show i ∈ (Track.record M f V z O L).A by rwa [Track.selected])
  · intro L U S _ hi _
    let d := Track.record M f V z O L
    by_cases hx : i ∈ missedSet M f O z (Recorder.save L) U S
    · have h := valid_record M f V z O L hm hf hi
      have hp := h.owners (member M f O z (Recorder.save L) U S i hx).1
      have he : i ∉ exterior f V z M O := fun he => (mem_filter.mp he).2.2.2 hp
      have hY : pool M f V z O d U = pool M f V z O d (U.erase i) := by
        ext j
        by_cases hj : j = i <;> simp [pool,high,he,hj]
      change Late.flag i (missed M d S (basis M f V z O d U)) ≤
        Late.flag i (missed M d S (basis M f V z O d (U.erase i)))
      unfold basis
      rw [hY]
    · unfold piece Late.flag
      rw [ite_eq_right hx]
      exact Late.flag_nonneg ..

end
end Secretary.Master.Posterior
