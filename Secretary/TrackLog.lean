import Secretary.Track
import Secretary.ExpectedRank

/-! The tracking record is a function of the ordered purchase labels.
Its buyers are exactly the high exterior purchases counted by N. -/
open SubmodularSecretary Finset
namespace Secretary.Payments.Track
open Arrival Residual Calendar Coupling
noncomputable section
variable {n : ℕ} (M : Constraint n) (f : Objective n) (V z : ℝ) (O : List (Fin n))
variable (l : Log n)

def record := (l.map Prod.snd).foldl (move M f V z O) (start M f V z O)

theorem last (v : ℝ) (i : Fin n) :
    record M f V z O (l ++ [(v,i)]) = move M f V z O (record M f V z O l) i := by
  simp [record,List.foldl_append]

theorem selected : (record M f V z O l).A = bought l := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l p ih =>
    obtain ⟨v,i⟩ := p
    rw [last]
    change insert i (record M f V z O l).A = _
    rw [ih]
    ext; simp [bought]

theorem valid_record (hm : MonotoneObjective f) (hf : Submodular f)
    (hi : M.indep (bought l) = true) : Valid M f V z O (record M f V z O l) := by
  induction l using List.reverseRecOn with
  | nil => exact valid_start M f V z O hm hf
  | append_singleton l p ih =>
    obtain ⟨v,i⟩ := p
    have he : bought (l ++ [(v,i)]) = insert i (bought l) := by ext; simp [bought]
    rw [he] at hi
    rw [last]
    apply valid_move M f V z O _ i hm hf (ih (M.hereditary (subset_insert _ _) hi))
    rwa [selected]

theorem high_append (X : Items n) (t : ℝ) (j : Fin n) :
    highBuys X f V z (l ++ [(t,j)]) =
      if j ∈ X ∧ z ≤ gain f V (bought l) j then insert j (highBuys X f V z l)
      else highBuys X f V z l := by
  classical
  apply Subset.antisymm
  · intro i hi
    obtain ⟨hx,w,a,ys,he,hz⟩ := mem_filter.mp hi
    induction ys using List.reverseRecOn with
    | nil =>
      have he' : l = w ∧ t = a ∧ j = i := by simpa using he
      obtain ⟨rfl,rfl,rfl⟩ := he'
      rw [ite_eq_left ⟨hx,hz⟩]
      exact mem_insert_self ..
    | append_singleton ys b _ =>
      have h0 : l = w ++ (a,i) :: ys := by
        rw [← List.cons_append,← List.append_assoc] at he
        exact List.append_inj_left' he rfl
      have hm : i ∈ highBuys X f V z l := mem_filter.mpr ⟨hx,w,a,ys,h0,hz⟩
      split
      · exact mem_insert_of_mem hm
      · exact hm
  · have hs : highBuys X f V z l ⊆ highBuys X f V z (l ++ [(t,j)]) := by
      intro i hi
      obtain ⟨hx,w,a,ys,he,hz⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨hx,w,a,ys ++ [(t,j)],by rw [he,List.append_assoc,List.cons_append],hz⟩
    split
    next h => exact insert_subset (mem_filter.mpr ⟨h.1,l,t,[],rfl,h.2⟩) hs
    exact hs

theorem buyers_eq : (record M f V z O l).B = highBuys (exterior f V z M O) f V z l := by
  induction l using List.reverseRecOn with
  | nil => ext; simp [record,start,highBuys]
  | append_singleton l p ih =>
    obtain ⟨v,i⟩ := p
    rw [last,high_append]
    simp only [move,selected,ih]

def buyerTally : Master.Tally n where
  labels _ L := (record M f V z O L).B
  congr _ _ _ h := by simp only [record,h]

theorem buyer_mean (hn : 0 < n) (s : ℝ) (hs : s ∈ Set.Icc cutoff 1) :
    ((buyerTally M f V z O).statistic M f).mean s =
      Master.N M f (exterior f V z M O) V z s := by
  have he : buyerTally M f V z O = Master.purchases f (exterior f V z M O) V z := by
    unfold buyerTally Master.purchases
    congr 1
    funext S L
    exact buyers_eq M f V z O L
  rw [he]
  exact Master.purchase_identity M f _ V z hn s hs

end
end Secretary.Payments.Track
