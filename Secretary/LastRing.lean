import Secretary.Flow

/-! Appending a single marked ring. A purchase can add a high label
only when the label belonged to the previous high exterior set. -/
open Finset SubmodularSecretary
namespace Secretary
open Payments Calendar Coupling
noncomputable section
variable {n : ℕ} (M : Constraint n) (f : Objective n)

def Coupling.appendMark (n : ℕ) (t : ℝ) :
    (l : List ℝ) → Marks n l × Fin n ≃ Marks n (l ++ [t])
  | [] => Equiv.prodComm Unit (Fin n)
  | _a :: l => (Equiv.prodAssoc (Fin n) (Marks n l) (Fin n)).trans
      (Equiv.prodCongr (Equiv.refl _) (appendMark n t l))

theorem Coupling.run_append (P : ℝ → Items n) (A : Items n)
    (l : List ℝ) (t : ℝ) (u : Marks n l) (i : Fin n) :
    let L := run M f P l A u
    run M f P (l ++ [t]) A (appendMark n t l (u,i)) =
      match ring (roster M f (A ∪ bought L) (P t)) i with
      | none => L
      | some j => L ++ [(t,j)] := by
  induction l generalizing A with
  | nil =>
    change run M f P [t] A (i,u) = _
    simp only [run,bought,List.map_nil,List.toFinset_nil,union_empty]
    cases ring (roster M f A (P t)) i <;> rfl
  | cons a l ih =>
    obtain ⟨j,u⟩ := u
    change run M f P (a :: (l ++ [t])) A (j,appendMark n t l (u,i)) = _
    simp only [run]
    cases h : ring (roster M f A (P a)) j with
    | none => exact ih A u
    | some k =>
      simp only [ih,bought,List.map_cons,List.toFinset_cons,union_insert,insert_union]
      split <;> rfl

namespace Residual
variable (S X : Items n) (V z : ℝ) (L : Log n)

theorem last_high (t : ℝ) (j : Fin n) (hj : j ∈ S \ bought L) :
    (highBuys X f V z (L ++ [(t,j)])).card ≤
    (highBuys X f V z L).card + if j ∈ high (bought L) S X f V z then 1 else 0 := by
  classical
  have h : highBuys X f V z (L ++ [(t,j)]) ⊆
      highBuys X f V z L ∪ (if j ∈ high (bought L) S X f V z then {j} else ∅) := by
    intro i hi
    obtain ⟨hx,w,a,ys,he,hz⟩ := mem_filter.mp hi
    induction ys using List.reverseRecOn with
    | nil =>
      have he' : L = w ∧ t = a ∧ j = i := by simpa using he
      obtain ⟨rfl,rfl,rfl⟩ := he'
      have hm : j ∈ high (bought L) S X f V z := mem_filter.mpr ⟨hj,hx,hz⟩
      exact mem_union_right _ (by simp [hm])
    | append_singleton ys b _ =>
      have h0 : L = w ++ (a,i) :: ys := by
        rw [← List.cons_append,← List.append_assoc] at he
        exact List.append_inj_left' he rfl
      exact mem_union_left _ (mem_filter.mpr ⟨hx,w,a,ys,h0,hz⟩)
  apply (card_le_card h).trans
  apply (card_union_le _ _).trans
  split <;> simp

theorem last_total (t : ℝ) (j : Fin n) (hj : j ∈ S \ bought L)
    (hi : M.indep (insert j (bought L)) = true)
    (hm : MonotoneObjective f) (hs : Submodular f) :
    (highBuys X f V z (L ++ [(t,j)])).card +
      rank M (bought (L ++ [(t,j)])) S X f V z ≤
    (highBuys X f V z L).card + rank M (bought L) S X f V z := by
  have he : bought (L ++ [(t,j)]) = insert j (bought L) := by
    ext i; simp [bought]
  rw [he]
  have h1 := last_high f S X V z L t j hj
  have h2 := purchase M (bought L) S X f V z hm hs j (mem_sdiff.mp hj).2 hi
  omega

end Residual
end
end Secretary
