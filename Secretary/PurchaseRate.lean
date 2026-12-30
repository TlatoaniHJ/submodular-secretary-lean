import Secretary.Nominations

/-! Identification of the purchase rate. The append equivalence preserves
the old marks and gives a separate uniform mark for the new ring. -/
open MeasureTheory Finset SubmodularSecretary
namespace Secretary.Master
open Coupling Calendar Arrival Residual
noncomputable section
variable {n : ℕ} (M : Constraint n) (f : Objective n) (X : Items n) (V z : ℝ)
variable (hn : 0 < n) (l : List ℝ) (t : ℝ)
variable (ho : l.Pairwise (· ≤ ·)) (hl : ∀ a ∈ l, a ≤ t)

def buy := (purchases f X V z).statistic M f
def nominate := (candidates M f X V z).statistic M f

include ho hl in
theorem mark_sum (b : Fin n → ℝ) (u : Marks n l) :
    ∑ i, (purchases f X V z).value M f t (l ++ [t]) b (appendMark n t l (u,i)) =
      n * (purchases f X V z).value M f t l b u +
      (candidates M f X V z).value M f t l b u := by
  simp only [value_increment M f X V z l t b u ho hl,sum_add_distrib,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul]
  congr 1
  rw [← sum_filter]
  simp [Tally.value]

include hn ho hl in
theorem avg_increment (b : Fin n → ℝ) :
    (n:ℝ) * (purchases f X V z).avg M f t (l ++ [t]) b =
      n * (purchases f X V z).avg M f t l b +
      (candidates M f X V z).avg M f t l b := by
  let e := appendMark n t l
  unfold Tally.avg
  rw [← Equiv.sum_comp e,← Fintype.card_congr e,Fintype.card_prod,Fintype.card_fin,
    Nat.cast_mul,Fintype.sum_prod_type]
  simp only [e,mark_sum M f X V z l t ho hl,sum_add_distrib,← mul_sum]
  rw [mul_div_assoc',mul_div_assoc',← add_div]
  rw [mul_comm (n:ℝ) (_ + _),mul_div_mul_right _ _ (by positivity : (n:ℝ) ≠ 0)]

include hn ho hl in
theorem read_increment :
    (n:ℝ) * (buy M f X V z).read t (l ++ [t]) =
      n * (buy M f X V z).read t l + (nominate M f X V z).read t l := by
  let P := purchases f X V z
  let C := candidates M f X V z
  change (n:ℝ) * P.read M f t (l ++ [t]) = n * P.read M f t l + C.read M f t l
  unfold Tally.read
  rw [← integral_const_mul,← integral_const_mul,
    ← integral_add ((P.avg_integrable M f t l).const_mul _) (C.avg_integrable M f t l)]
  exact integral_congr_ae (Filter.Eventually.of_forall (avg_increment M f X V z hn l t ho hl))

theorem buy_empty : (buy M f X V z).read 0 [] = 0 := by
  have he : highBuys X f V z [] = ∅ := by ext; simp [highBuys]
  change (purchases f X V z).read M f 0 [] = 0
  simp [Tally.read,Tally.avg,Tally.value,purchases,run,he]

include hn in
theorem purchase_identity (ht : t ∈ Set.Icc cutoff 1) :
    (buy M f X V z).mean t = primitive (nominate M f X V z) t := by
  have h (q : List ℝ) (hq : q.Pairwise (· ≤ ·)) (a : ℝ) (ha : ∀ b ∈ q, b ≤ a) :
      (n:ℝ) * (buy M f X V z).read 0 (q ++ [a]) =
        n * (buy M f X V z).read 0 q + (nominate M f X V z).read a q :=
    read_increment M f X V z hn q a hq ha
  exact rate_identity (nominate M f X V z)
    ((candidates M f X V z).observable_stat M f) hn _ (buy_empty M f X V z) h t ht

end
end Secretary.Master
