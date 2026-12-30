import Secretary.ProbeMean

/-! A signed change at the final ring, with a fixed sample horizon t.
The second time s controls which labels the algorithm can nominate. -/
open Finset MeasureTheory ProbabilityTheory SubmodularSecretary
namespace Secretary.Master.Probe
open Calendar Payments Residual Coupling Arrival
noncomputable section
variable {n : ℕ} (M : Constraint n) (f : Objective n)

abbrev Value (n : ℕ) := Items n → Items n → ℝ
/-- The accepted set and the update are determined by the record.
This interface is used only for averaging, never by the online rule. -/
class Dynamics (n : ℕ) (α : Type) [Recorder n α] where
  accepted : α → Items n
  next : α → Fin n → α
  bought_eq : ∀ L : Log n, accepted (Recorder.save L) = bought L
  append : ∀ (L : Log n) t i, Recorder.save (L ++ [(t,i)]) = next (Recorder.save L) i

instance (n : ℕ) : Dynamics n (Items n) where
  accepted := id
  next A i := insert i A
  bought_eq _ := rfl
  append L t i := by simp [bought]

@[simp] theorem accepted_items (A : Items n) : Dynamics.accepted A = (A : Items n) := rfl
@[simp] theorem next_items (A : Items n) (i : Fin n) :
    Dynamics.next A i = insert i A := rfl

variable {α : Type} [Recorder n α] [Dynamics n α]
variable (H : α → Items n → ℝ) (t s : ℝ) (l : List ℝ)

def lift : Measurement n α := fun A _ S => H A S

def drift : Measurement n α := fun A U S =>
  ∑ i ∈ roster M f (Dynamics.accepted A) U, (H (Dynamics.next A i) S - H A S)

omit [Dynamics n α] in
theorem read_initial :
    read M f (lift H) t s [] = ∫ b, H (Recorder.save (n := n) []) (visible b t) ∂birthLaw n := by
  have hc : Fintype.card (Marks n []) = 1 := Fintype.card_unit
  simp [read,avg,evalMark,lift,run,hc]

theorem mark_sum (b : Fin n → ℝ) (w : Marks n l) :
    (∑ i, evalMark M f (lift H) t s (l ++ [s]) b (appendMark n s l (w,i))) =
      n * evalMark M f (lift H) t s l b w + evalMark M f (drift M f H) t s l b w := by
  let A : α := Recorder.save (run M f (visible b) l ∅ w)
  let S := visible b t
  let G := roster M f (bought (run M f (visible b) l ∅ w)) (visible b s)
  have hh (i : Fin n) :
      evalMark M f (lift H) t s (l ++ [s]) b (appendMark n s l (w,i)) =
        H A S + if i ∈ G then H (Dynamics.next A i) S - H A S else 0 := by
    simp only [evalMark,lift,run_append,empty_union,ring]
    by_cases hi : i ∈ G
    · simp only [G] at hi
      simp only [A,S,G,hi,ite_true,Dynamics.append,add_sub_cancel]
    · simp only [G] at hi
      simp only [A,S,G,hi,ite_false,add_zero]
  simp only [hh,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [← sum_filter]
  simp [G,S,A,evalMark,lift,drift,Dynamics.bought_eq]

variable (hn : 0 < n)
include hn in
theorem avg_increment (b : Fin n → ℝ) :
    (n:ℝ) * avg M f (lift H) t s (l ++ [s]) b =
      n * avg M f (lift H) t s l b + avg M f (drift M f H) t s l b := by
  let e := appendMark n s l
  unfold avg
  rw [← Equiv.sum_comp e,← Fintype.card_congr e,Fintype.card_prod,Fintype.card_fin,
    Nat.cast_mul,Fintype.sum_prod_type]
  simp only [e,mark_sum M f H t s l,sum_add_distrib,← mul_sum]
  rw [mul_div_assoc',mul_div_assoc',← add_div]
  rw [mul_comm (n:ℝ) (_ + _),mul_div_mul_right _ _ (by positivity : (n:ℝ) ≠ 0)]

include hn in
theorem read_increment :
    (n:ℝ) * read M f (lift H) t s (l ++ [s]) =
      n * read M f (lift H) t s l + read M f (drift M f H) t s l := by
  unfold read
  rw [← integral_const_mul,← integral_const_mul,
    ← integral_add ((integrable_avg M f (lift H) t s l).const_mul _)
      (integrable_avg M f (drift M f H) t s l)]
  exact integral_congr_ae (Filter.Eventually.of_forall (avg_increment M f H t s l hn))

end
end Secretary.Master.Probe
