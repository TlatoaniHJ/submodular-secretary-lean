import Secretary.Exposure

/-! The deletion estimate summed over master-clock marks. Each label
uses its own coupling. Full histories are reindexed separately for
each label before the bounds are summed. -/
open Finset SubmodularSecretary
namespace Secretary
open Payments Calendar Coupling
noncomputable section
variable {n : ℕ} (M : Constraint n) (f : Objective n)

theorem Coupling.feasible (P : ℝ → Items n) (l : List ℝ) (A : Items n)
    (ht : l.Pairwise (· ≤ ·)) (hp : Monotone P)
    (ha : ∀ t ∈ l, A ⊆ P t) (hi : M.indep A = true) (u : Marks n l) :
    M.indep (A ∪ bought (run M f P l A u)) = true := by
  induction l generalizing A with
  | nil => simpa [run,bought] using hi
  | cons t l ih =>
    obtain ⟨he,hl⟩ := List.pairwise_cons.mp ht
    obtain ⟨i,u⟩ := u
    have ha' := ha t (List.mem_cons_self ..)
    have htail := fun a (h : a ∈ l) => ha a (List.mem_cons_of_mem _ h)
    rw [run]
    cases h : ring (roster M f A (P t)) i with
    | none => exact ih A hl htail hi u
    | some j =>
      obtain ⟨hj,hI⟩ := chosen M f A (P t) ha' hi h
      have hnext (a : ℝ) (h : a ∈ l) : insert j A ⊆ P a :=
        insert_subset (hp (he a h) (mem_sdiff.mp hj).1) (htail a h)
      simpa [bought,union_insert,insert_union] using ih (insert j A) hl hnext hI u

namespace Residual
open scoped Classical
variable (X : Items n) (V z : ℝ) (b : Fin n → ℝ) (s : ℝ) (l : List ℝ)

def pivotal (x : Fin n) (u : Marks n l) :=
  exposed M (insert x (visible b s)) X f V z
    (run M f (eraseAt x (visible b)) l ∅ u) x

theorem pivotal_update (x : Fin n) (u : Marks n l) (r : ℝ) :
    pivotal M f X V z (Function.update b x r) s l x u ↔ pivotal M f X V z b s l x u := by
  have he : insert x (visible (Function.update b x r) s) = insert x (visible b s) := by
    ext i
    by_cases hi : i = x <;> simp [hi]
  rw [pivotal,pivotal,he,deleted_birth]

def total (u : Marks n l) : ℝ :=
  let L := run M f (visible b) l ∅ u
  ((highBuys X f V z L).card : ℝ) + rank M (bought L) (visible b s) X f V z

theorem mark_bound (hm : MonotoneObjective f) (hs : Submodular f)
    (ht : l.Pairwise (· ≤ ·)) :
    ∑ x, ∑ u, (if b x ≤ s ∧ pivotal M f X V z b s l x u then (1:ℝ) else 0) ≤
      ∑ u, total M f X V z b s l u := by
  let L := run M f (visible b) l ∅
  let C := fun u => charged M (visible b s) X f V z (L u)
  have h (x : Fin n) :
      ∑ u, (if b x ≤ s ∧ pivotal M f X V z b s l x u then (1:ℝ) else 0) ≤
      ∑ u, if x ∈ C u then (1:ℝ) else 0 := by
    obtain ⟨π,hπ⟩ := couple M f x (visible b) l ∅ ht (visible_mono _)
      (fun _ _ => empty_subset _) M.empty
    rw [← Equiv.sum_comp π (fun u => if x ∈ C u then (1:ℝ) else 0)]
    apply sum_le_sum
    intro u _
    split
    next hx =>
      have hm' := (mem_visible b s x).mpr hx.1
      have he := hx.2
      rw [pivotal,insert_eq_of_mem hm'] at he
      have hc : x ∈ C (π u) := charge M _ X f V z _ _ x hm hs hm' (hπ u) he
      simp [hc]
    · split <;> simp
  apply le_trans (sum_le_sum (s := univ) fun x _ => h x)
  rw [sum_comm]
  apply sum_le_sum
  intro u _
  have hi : M.indep (bought (L u)) = true := by
    simpa only [empty_union,L] using feasible M f (visible b) l ∅ ht (visible_mono _)
      (fun _ _ => empty_subset _) M.empty u
  have hc : (C u).card ≤ (highBuys X f V z (L u)).card +
      rank M (bought (L u)) (visible b s) X f V z := charged_bound _ _ _ _ _ _ _ hi
  have hsum : ∑ x, (if x ∈ C u then (1:ℝ) else 0) = ((C u).card : ℝ) := by
    rw [← sum_filter,show univ.filter (fun x => x ∈ C u) = C u by ext; simp]
    simp
  rw [hsum]
  dsimp only [total]
  exact_mod_cast hc

end Residual
end
end Secretary
