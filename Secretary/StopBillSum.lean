import Secretary.StopPointDelta

/-! Separate the changes on a complete trajectory into a finite sum
of arrival and purchase terms. -/
open Finset SubmodularSecretary MeasureTheory
namespace Secretary.RankStop
noncomputable section
open Profiles
variable {n k : ℕ}
open Calendar (visible)
open Residual (birthLaw unitBirth)


variable (p : Plan k) (f : Objective n) (S : Items n) (r : Purchases n) (x : Fin n)


theorem fees_sum {α : Type} (s : Finset α) (F : α → Events ℝ → ℝ × ℝ → ℝ) (w : Events ℝ) :
    feesInOrder (fun v e => ∑ i ∈ s, F i v e) w = ∑ i ∈ s, feesInOrder (F i) w := by
  unfold feesInOrder
  generalize w = u
  -- Keep the list used for each past fixed in the sum over events.
  suffices ∀ l : Events ℝ, (l.map (fun e => ∑ i ∈ s,
      F i (u.filter (fun y => y.1 < e.1)) e)).sum =
      ∑ i ∈ s, (l.map (fun e => F i (u.filter (fun y => y.1 < e.1)) e)).sum from this u
  intro l
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons,List.sum_cons,ih,sum_add_distrib]

theorem fees_scalar (F : Events ℝ → ℝ × ℝ → ℝ) (c : ℝ) (w : Events ℝ) :
    feesInOrder (fun v e => F v e * c) w = feesInOrder F w * c :=
  List.sum_map_mul_right w _ _

variable (b : Fin n → ℝ) (V : Potential n)

theorem fees_expand (w : Events ℝ) :
    feesInOrder (pointDelta p b (projection f b V)) w =
      ∑ i : Fin n, ∑ A : Items n, ∑ u ∈ sequences n k,
        feesInOrder (pointBill p f A u i b) w * onPurchase A u i V := by
  have he := funext (fun w => funext (pointDelta_eq p f b V w))
  rw [he]
  simp only [fees_sum,fees_scalar]

def totalBill (w : Events ℝ) :=
  labelBill p f S r x b w * onArrival S r x V +
    feesInOrder (pointBill p f S r x b) (timeSort w) * onPurchase S r x V

theorem sum_bill (hb : Function.Injective b) (w : Events ℝ)
    (hw : (w.map Prod.fst).Nodup) (hu : ∀ e ∈ w, e.1 ∈ Set.Icc (0:ℝ) 1)
    (ht : ∀ e ∈ w, ∀ i, b i ≠ e.1) :
    projection f b V (pathAt p 1 w) univ - V ∅ [] =
      ∑ i : Fin n, ∑ A : Items n, ∑ u ∈ sequences n k, totalBill p f A u i b V w := by
  have hm : ∀ e ∈ timeSort w, e ∈ w := fun _ h => (List.perm_insertionSort dated w).mem_iff.mp h
  have h := mixed_balance p b (projection f b V) hb (timeSort w)
    (timeSort_strict hw) (fun e he => ht e (hm e he))
  have he : pathAt p 1 w = picks p (timeSort w) :=
    upto_eq p _ (fun e he => (hu e (hm e he)).2)
  rw [he]
  simp only [labelDelta_eq,fees_expand] at h
  simp only [totalBill,sum_add_distrib]
  exact h

end
end Secretary.RankStop
