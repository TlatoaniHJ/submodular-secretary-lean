import Secretary.LastRing
import Secretary.Window

/-! A master ring may leave the state unchanged. Otherwise it makes
one feasible purchase. Appending a uniform mark preserves the old
mark law and can only lower the expected residual potential. -/
open Finset MeasureTheory SubmodularSecretary
namespace Secretary
open Coupling Payments Calendar
noncomputable section
variable {n : ℕ} (M : Constraint n) (f : Objective n)

theorem Coupling.seen (P : ℝ → Items n) (l : List ℝ) (A : Items n)
    (ht : l.Pairwise (· ≤ ·)) (hp : Monotone P)
    (ha : ∀ t ∈ l, A ⊆ P t) (hi : M.indep A = true) (u : Marks n l)
    (s : ℝ) (hs : ∀ a ∈ l, a ≤ s) :
    bought (run M f P l A u) ⊆ P s := by
  induction l generalizing A with
  | nil => simp [run,bought]
  | cons t l ih =>
    obtain ⟨he,hl⟩ := List.pairwise_cons.mp ht
    obtain ⟨i,u⟩ := u
    have ha' := ha t (List.mem_cons_self ..)
    have htail := fun a (h : a ∈ l) => ha a (List.mem_cons_of_mem _ h)
    have htime := fun a (h : a ∈ l) => hs a (List.mem_cons_of_mem _ h)
    rw [run]
    cases h : ring (roster M f A (P t)) i with
    | none => exact ih A hl htail hi u htime
    | some j =>
      obtain ⟨hj,hI⟩ := chosen M f A (P t) ha' hi h
      have hnext (a : ℝ) (h : a ∈ l) : insert j A ⊆ P a :=
        insert_subset (hp (he a h) (mem_sdiff.mp hj).1) (htail a h)
      have hj' := hp (hs t (List.mem_cons_self ..)) (mem_sdiff.mp hj).1
      simpa [bought] using insert_subset hj' (ih (insert j A) hl hnext hI u htime)

namespace Residual
variable (X : Items n) (V z : ℝ) (hm : MonotoneObjective f) (hf : Submodular f)
variable (l : List ℝ) (ht : l.Pairwise (· ≤ ·)) (t : ℝ) (hl : ∀ a ∈ l, a ≤ t)

include hm hf ht hl in
theorem at_ring (u : Marks n l) (i : Fin n) (b : Fin n → ℝ) :
    total M f X V z b t (l ++ [t]) (appendMark n t l (u,i)) ≤ total M f X V z b t l u := by
  let L := run M f (visible b) l ∅ u
  have hi : M.indep (bought L) = true := by
    simpa only [empty_union,L] using feasible M f (visible b) l ∅ ht (visible_mono _)
      (fun _ _ => empty_subset _) M.empty u
  have hs : bought L ⊆ visible b t :=
    seen M f (visible b) l ∅ ht (visible_mono _) (fun _ _ => empty_subset _) M.empty u t hl
  simp only [total,run_append,empty_union]
  cases h : ring (roster M f (bought L) (visible b t)) i with
  | none =>
    simp
  | some j =>
    obtain ⟨hj,hI⟩ := chosen M f (bought L) (visible b t) hs hi h
    have he := last_total M f (visible b t) X V z L t j hj hI hm hf
    dsimp only [L] at he
    simp only
    exact_mod_cast he

include hm hf ht hl in
theorem ring_mean (hn : 0 < n) :
    potential M f X V z t (l ++ [t]) ≤ potential M f X V z t l := by
  let e := appendMark n t l
  let a := fun u => ∫ b, total M f X V z b t l u ∂birthLaw n
  let d := fun y => ∫ b, total M f X V z b t (l ++ [t]) y ∂birthLaw n
  have h : (∑ y, d y) ≤ (∑ u, a u) * (n:ℝ) := by
    rw [← Equiv.sum_comp e d,Fintype.sum_prod_type,sum_mul]
    apply sum_le_sum
    intro u _
    calc
      _ ≤ ∑ _i : Fin n, a u := by
        apply sum_le_sum
        intro i _
        exact integral_mono (total_integrable _ _ _ _ _ _ _ _)
          (total_integrable _ _ _ _ _ _ _ _) (at_ring M f X V z hm hf l ht t hl u i)
      _ = _ := by simp [mul_comm]
  unfold potential
  rw [← Fintype.card_congr e,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul]
  exact (div_le_div_of_nonneg_right h (by positivity)).trans_eq
    (mul_div_mul_right _ _ (by positivity : (n : ℝ) ≠ 0))

end Residual
end
end Secretary
