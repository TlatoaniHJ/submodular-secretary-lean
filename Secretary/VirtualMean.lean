import Secretary.TrackRates
import Secretary.LossIntegral

/-! The tracking record as an instance of the master-clock drift identity.
The record depends only on ordered labels, with a fixed comparator and
threshold. -/
open Finset MeasureTheory SubmodularSecretary
namespace Secretary.Master.Virtual
open Payments Payments.Track Calendar Arrival Residual Coupling Probe
noncomputable section
variable {n : ℕ} (M : Constraint n) (f : Objective n) (O : List (Fin n)) (z : ℝ)

structure Snapshot (M : Constraint n) (f : Objective n) (O : List (Fin n)) (z : ℝ) where
  data : Track n

instance : Recorder n (Snapshot M f O z) where
  finite := Finite.of_injective Snapshot.data (by rintro ⟨a⟩ ⟨b⟩ h; cases h; rfl)
  save L := ⟨Track.record M f (f O.toFinset) z O L⟩
  congr _ _ h := by simp only [Track.record,h]

instance : Dynamics n (Snapshot M f O z) where
  accepted r := r.data.A
  next r i := ⟨move M f (f O.toFinset) z O r.data i⟩
  bought_eq := selected M f (f O.toFinset) z O
  append L t i := congrArg Snapshot.mk (Track.last M f (f O.toFinset) z O L t i)

abbrev Rank (n : ℕ) := Track n → Items n → ℝ

def get (F : Rank n) (r : Snapshot M f O z) := F r.data

def value (F : Rank n) := mean M f (lift (get M f O z F))

def rate (F : Rank n) := mean M f (drift M f (get M f O z F))

theorem identity (F : Rank n) (hn : 0 < n) (t s : ℝ) (hs : s ∈ Set.Icc cutoff 1) :
    value M f O z F t s =
      (∫ b, F (start M f (f O.toFinset) z O) (visible b t) ∂birthLaw n) +
      ∫ v in cutoff..s, rate M f O z F t v / v :=
  drift_identity M f t s (get M f O z F) hn hs

theorem q_identity (hn : 0 < n) (hi : M.indep O.toFinset = true)
    (t s : ℝ) (hs : s ∈ Set.Icc cutoff 1) :
    value M f O z (q M) t s =
      surplus M f O z t + ∫ v in cutoff..s, rate M f O z (q M) t v / v := by
  rw [identity M f O z (q M) hn t s hs]
  simp only [fun S => (initial M f z O S hi).1]
  rfl

theorem j_identity (hn : 0 < n) (hi : M.indep O.toFinset = true)
    (t s : ℝ) (hs : s ∈ Set.Icc cutoff 1) :
    value M f O z (j M) t s = ∫ v in cutoff..s, rate M f O z (j M) t v / v := by
  rw [identity M f O z (j M) hn t s hs]
  simp only [fun S => (initial M f z O S hi).2,integral_zero,zero_add]

end
end Secretary.Master.Virtual
