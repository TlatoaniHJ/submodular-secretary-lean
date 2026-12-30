import Secretary.RingLoss

/-! Expected loss from unpurchased owners. The exterior set may use the
earlier visible labels provided erasing a free owner has no effect. -/
open Set MeasureTheory ProbabilityTheory
open scoped NNReal
namespace Secretary.General.Forecast.Rings
open Combination Enclosure.Program
noncomputable section

open SubmodularSecretary
open scoped Classical ENNReal
variable {n : ℕ}
open Finset
variable (M : Constraint n) (f : Objective n)

variable (P : Snapshot n → Items n) (D : Snapshot n → Items n → Items n)

def Stable : Prop :=
  ∀ q S x, x ∈ P q \ q.1.1 → D q (S.erase x) = D q S

def missing (q : Snapshot n) (S T : Items n) := losses M (P q) q.1.1 (D q S) T

def markLoss (x : Fin n) (all : Bool) (S : Items n) (q : Snapshot n) : ℝ :=
  if x ∈ missing M P D q S (if all then univ else insert x S) then 1 else 0

theorem markLoss_bound (x : Fin n) (b : Bool) (S : Items n) (q : Snapshot n) :
    markLoss M P D x b S q ∈ Icc (0:ℝ) 1 := by
  unfold markLoss
  split_ifs <;> simp

theorem markLoss_free (x : Fin n) (b : Bool) (S : Items n) (q : Snapshot n)
    (hx : x ∈ q.1.1) : markLoss M P D x b S q = 0 := by
  apply ite_eq_right
  exact fun h => (Finset.mem_sdiff.mp (Finset.mem_inter.mp (losses_subset M h)).1).2 hx

theorem markLoss_erase (hd : Stable P D) (x : Fin n) (b : Bool) (S : Items n) (q : Snapshot n) :
    markLoss M P D x b (S.erase x) q = markLoss M P D x b S q := by
  by_cases hx : x ∈ P q \ q.1.1
  · simp only [markLoss,missing,hd q S x hx,Finset.insert_erase_eq_insert]
    rfl
  have he (U V : Items n) : x ∉ missing M P D q U V :=
    fun h => hx (Finset.mem_inter.mp (losses_subset M h)).1
  simp only [markLoss,he,↓reduceIte]

def observedLoss (s t : ℝ) (z : Seeds n) : ℝ :=
  (missing M P D (trace M f (record s z)) (shown z s) (shown z t)).card

def totalLoss (s : ℝ) (z : Seeds n) : ℝ :=
  (missing M P D (trace M f (record s z)) (shown z s) univ).card

def fee (x : Fin n) (b : Bool) (s : ℝ) :=
  price M f x (markLoss M P D x b) s s

theorem fee_int (x : Fin n) (b : Bool) (s : ℝ) : Integrable (fee M f P D x b s) (joint n) :=
  price_int M f x (markLoss_bound M P D x b) s s

theorem fee_eq (hd : Stable P D) (x : Fin n) (b : Bool) (s : ℝ) (z : Seeds n) :
    fee M f P D x b s z = markLoss M P D x b (shown z s) (trace M f (record s z)) := by
  rw [fee,price,shown_hide,markLoss_erase M P D hd]

theorem sum_loss (s t : ℝ) (z : Seeds n) :
    observedLoss M f P D s t z =
      ∑ x, if x ∈ missing M P D (trace M f (record s z)) (shown z s) (shown z t)
        then (1:ℝ) else 0 := by
  simp [observedLoss]

theorem sum_all (hd : Stable P D) (s : ℝ) (z : Seeds n) :
    totalLoss M f P D s z = ∑ x, fee M f P D x true s z := by
  simp_rw [fee_eq M f P D hd]
  simp [totalLoss,markLoss]

theorem sum_seen (hd : Stable P D) (s : ℝ) (z : Seeds n) :
    observedLoss M f P D s s z =
      ∑ x, included x (fee M f P D x false s) s z := by
  rw [sum_loss]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [included,fee_eq M f P D hd]
  by_cases hx : x ∈ shown z s
  · simp [hx,markLoss,Finset.insert_eq_of_mem hx]
  have hn : x ∉ missing M P D (trace M f (record s z)) (shown z s) (shown z s) :=
    fun h => hx (Finset.mem_inter.mp (losses_subset M h)).2
  simp [hx,hn]

theorem sum_sandwich (hd : Stable P D) {s t : ℝ} (hst : s ≤ t) (z : Seeds n) :
    (∑ x, included x (fee M f P D x false s) t z) ≤ observedLoss M f P D s t z ∧
    observedLoss M f P D s t z ≤ ∑ x, included x (fee M f P D x true s) t z := by
  rw [sum_loss]
  constructor
  · refine Finset.sum_le_sum fun x _ => ?_
    rw [included,fee_eq M f P D hd]
    by_cases hx : x ∈ shown z t
    · have hh := Finset.insert_subset hx (shown_mono z hst)
      simp only [hx,↓reduceIte,markLoss,Bool.false_eq_true]
      split
      next h =>
        split
        · exact le_rfl
        next hn => exact (hn (losses_mono M hh h)).elim
      split <;> norm_num
    simp only [hx,↓reduceIte]
    split <;> norm_num
  · refine Finset.sum_le_sum fun x _ => ?_
    rw [included,fee_eq M f P D hd]
    split
    next h =>
      have hx := (Finset.mem_inter.mp (losses_subset M h)).2
      simp only [hx,↓reduceIte,markLoss]
      split
      · exact le_rfl
      next hn => exact (hn (losses_mono M (Finset.subset_univ _) h)).elim
    unfold markLoss
    split_ifs <;> norm_num

end
end Secretary.General.Forecast.Rings
