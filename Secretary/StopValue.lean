import Secretary.StopInterlace

/-! Recover the value under independent uniform births by averaging
the fixed-slot experiment over the core birth vector. -/
open Finset SubmodularSecretary MeasureTheory
namespace Secretary.RankStop
noncomputable section
open Profiles
variable {n : ℕ} (f : Objective n)
open Residual (birthLaw unitBirth)
open Calendar (visible visible_mono)

variable (O : Items n) (l : List Stop)

def scheduleValue := ∫ b, value f (visible b) l (initial n) true ∂birthLaw n

def slotValue (b : Fin n → ℝ) :=
  expected f O l (slotSet O b) (frequency l) (history l)

theorem value_ext (P Q : ℝ → Items n) (h : ∀ e ∈ l, P e.time = Q e.time)
    (s : State n) (first : Bool) : value f P l s first = value f Q l s first := by
  induction l generalizing s first with
  | nil => rfl
  | cons e l ih =>
    rw [value,value,h e (List.mem_cons_self ..)]
    exact sum_congr rfl fun u _ => congrArg (_ * ·)
      (ih (fun a ha => h a (List.mem_cons_of_mem _ ha)) _ _)

theorem value_integrable :
    Integrable (fun b => value f (visible b) l (initial n) true) (birthLaw n) := by
  apply Residual.observable 0 (l.map Stop.time)
  intro b c _ he
  exact value_ext f l _ _ (fun e h => he _ (List.mem_map_of_mem h)) _ _

theorem slotValue_eq (b : Fin n → ℝ) :
    slotValue f O l b =
      ∑ p : Equiv.Perm O, uniform p *
        ∫ c, value f (visible (interlace O p b c)) l (initial n) true ∂birthLaw n := by
  apply sum_congr rfl
  intro p _
  apply congrArg (uniform p * ·)
  let W := fun (P : ℝ → Items n) t => labels O (slotSet O b t) p ∪ (P t \ O)
  have h := frequency_mean l (fun P => value f (W P) l (initial n) true)
    (fun P Q he => value_ext f l (W P) (W Q) (fun e h => by simp only [W,he e h]) _ _)
  refine h.trans ?_
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun c => value_ext f l _ _ ?_ _ _
  exact fun e _ => (interlace_visible O p b c e.time).symm

theorem slotValue_mean :
    Integrable (slotValue f O l) (birthLaw n) ∧
    (∫ b, slotValue f O l b ∂birthLaw n) = scheduleValue f l := by
  have h (p : Equiv.Perm O) := interlace_mean O p (value_integrable f l)
  have hi (p : Equiv.Perm O) (_ : p ∈ univ) := (h p).1.const_mul (uniform p)
  rw [show slotValue f O l = _ from funext (slotValue_eq f O l)]
  refine ⟨integrable_finsetSum _ hi,?_⟩
  rw [integral_finsetSum _ hi]
  calc
    _ = ∑ p : Equiv.Perm O, uniform p * scheduleValue f l := by
      refine sum_congr rfl fun p _ => ?_
      rw [integral_const_mul,(h p).2]
      rfl
    _ = _ := by rw [← sum_mul,uniform_mass,one_mul]

end
end Secretary.RankStop
