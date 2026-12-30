import Secretary.Prior
import Secretary.RowBound

/-! Applying the finite hard law to a query oracle specified only on its support. -/
open Finset SubmodularSecretary
namespace Secretary.Partition.Row.Hard
noncomputable section

variable {k n : ℕ} {r B : ℝ} (D : Hard k r B) {Ω : Type}

def law : Prior D.Ticket := ⟨D.mass,D.nonneg,D.total⟩
def peak (a : D.Ticket) := D.pay a (D.best a)

theorem expectation : D.law.mean D.peak = 1 := D.mean

/-- A prefix oracle on the finite support extends to arbitrary weight vectors.
The completion is used only to build a legal stopping plan. -/
theorem extend_local (item : Fin k ↪ Fin n) (F : D.Ticket → Objective n)
    (hf : ∀ a b S, (∀ i, item i ∈ S → D.pay a i = D.pay b i) → F a S = F b S) :
    ∃ G, Local item G ∧ ∀ a, G (D.pay a) = F a := by
  classical
  let mask := fun (S : Items n) (w : Fin k → ℝ) i => if item i ∈ S then w i else 0
  let g := fun S w => if h : ∃ a, mask S (D.pay a) = w then F h.choose S else 0
  refine ⟨fun w S => g S (mask S w),?_,?_⟩
  · intro u v S h
    apply congrArg (g S)
    funext i
    by_cases hi : item i ∈ S
    · simp [mask,hi,h i hi]
    · simp [mask,hi]
  intro a
  funext S
  have h : ∃ b, mask S (D.pay b) = mask S (D.pay a) := ⟨a,rfl⟩
  dsimp only [g]
  rw [dite_eq_left h]
  apply hf
  intro i hi
  simpa [mask,hi] using congrFun h.choose_spec i

def caught (item : Fin k ↪ Fin n) (a : D.Ticket) (S : Items n) :=
  if item (D.best a) ∈ S then D.peak a else 0

theorem caught_bounds (item : Fin k ↪ Fin n) (a : D.Ticket) (S : Items n) :
    0 ≤ D.caught item a S ∧ D.caught item a S ≤ D.peak a := by
  have h : 0 ≤ D.peak a := (D.positive a).le
  unfold caught
  split <;> simp [h]

theorem local_bound (c : Parts n) (item : Fin k ↪ Fin n)
    (hc : ∀ i j, c (item i) = c (item j))
    (F : D.Ticket → Objective n)
    (hf : ∀ a b S, (∀ i, item i ∈ S → D.pay a i = D.pay b i) → F a S = F b S)
    (P : TimedPolicy Ω n) (hp : Legal c P) (s : Ω)
    (t : Fin n → ℝ) (ht : Function.Injective t) :
    D.law.mean (fun a => D.caught item a (timedOutput P n (F a) s t)) < r := by
  obtain ⟨G,hg,he⟩ := D.extend_local item F hf
  have h := D.timed_bound c item hc G hg P hp s t ht
  simpa only [Prior.mean,law,caught,peak,he,mul_ite,mul_one,mul_zero] using h

end
end Secretary.Partition.Row.Hard
