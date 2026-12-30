import Secretary.StopSymmetric

/-! The continuation value of the online rule under sampling without
replacement. The recursion depends only on the observed labels and the
ordered purchases. -/
open Finset SubmodularSecretary MeasureTheory
namespace Secretary.RankStop
noncomputable section
open Profiles
variable {n k : ℕ}
open Calendar (visible)
open Residual (birthLaw unitBirth)


variable (p : Plan k) (f : Objective n) (S : Items n) (r : Purchases n) (x : Fin n)


abbrev Potential (n : ℕ) := Items n → Purchases n → ℝ

def afterArrival (V : Potential n) :=
  V (insert x S) r + acceptProb p f S r x * (V (insert x S) (x :: r) - V (insert x S) r)

def forecast : ℕ → Potential n
  | 0 => fun _ u => f u.toFinset
  | m+1 => fun A u =>
      (∑ i ∈ Aᶜ, afterArrival p f A u i (forecast m)) / Aᶜ.card

def future : Potential n := fun A => forecast p f Aᶜ.card A

theorem future_terminal : future p f univ r = f r.toFinset := by
  simp [future,forecast]

theorem future_step (h : Sᶜ.Nonempty) :
    future p f S r = (∑ i ∈ Sᶜ, afterArrival p f S r i (future p f)) / Sᶜ.card := by
  have hc := card_pos.mpr h
  obtain ⟨m,hm⟩ : ∃ m, Sᶜ.card = m+1 := ⟨Sᶜ.card-1,by omega⟩
  conv_lhs => rw [future,hm,forecast]
  apply congrArg (· / (Sᶜ.card:ℝ))
  apply sum_congr rfl
  intro i hi
  have he : (insert i S)ᶜ.card = m := by
    rw [compl_insert,card_erase_of_mem hi,hm,Nat.succ_sub_one]
  simp only [afterArrival,future,he]

def onArrival (V : Potential n) := V (insert x S) r - V S r

def onPurchase (V : Potential n) := V (insert x S) (x :: r) - V (insert x S) r

theorem cancel_future :
    ∑ i ∈ Sᶜ, (onArrival S r i (future p f) +
      acceptProb p f S r i * onPurchase S r i (future p f)) = 0 := by
  by_cases h : Sᶜ.Nonempty
  · have hc : (0:ℝ) < Sᶜ.card := by exact_mod_cast card_pos.mpr h
    have he := (eq_div_iff hc.ne').mp (future_step p f S r h)
    have hi (i : Fin n) :
        onArrival S r i (future p f) + acceptProb p f S r i * onPurchase S r i (future p f) =
          afterArrival p f S r i (future p f) - future p f S r := by
      unfold onArrival onPurchase afterArrival
      ring
    simp only [hi,sum_sub_distrib,sum_const,nsmul_eq_mul,← he,mul_comm,sub_self]
  · simp [not_nonempty_iff_eq_empty.mp h]

end
end Secretary.RankStop
