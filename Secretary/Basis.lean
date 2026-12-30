import Secretary.Scan

open Finset
namespace Secretary
variable {n : ℕ}

/-- Rank on the finite labelled ground set. -/
def Constraint.rank (M : Constraint n) (S : Items n) : ℕ :=
  (S.powerset.filter (fun B => M.indep B)).sup Finset.card

def Basis (M : Constraint n) (S B : Items n) : Prop :=
  B ⊆ S ∧ M.indep B = true ∧ ∀ x ∈ S, x ∉ B → M.indep (insert x B) ≠ true

theorem Basis.largest {M : Constraint n} {S B : Items n} (h : Basis M S B)
    {D : Items n} (hs : D ⊆ S) (hd : M.indep D = true) : D.card ≤ B.card := by
  by_contra! lt
  obtain ⟨x,hx,hi⟩ := M.exchange h.2.1 hd lt
  exact h.2.2 x (hs (mem_sdiff.mp hx).1) (mem_sdiff.mp hx).2 hi

theorem Basis.card {M : Constraint n} {S B : Items n} (h : Basis M S B) :
    B.card = M.rank S := by
  unfold Constraint.rank
  apply le_antisymm
  · exact le_sup (f := Finset.card) (mem_filter.mpr ⟨mem_powerset.mpr h.1, h.2.1⟩)
  · apply Finset.sup_le
    intro D hD
    exact h.largest (mem_powerset.mp (mem_filter.mp hD).1) (mem_filter.mp hD).2

namespace Arrival
variable (M : Constraint n) (seen : Items n)

/-- An extension contains the original choices, adds only scanned elements,
and each rejected item still fails its independence test at the end. -/
theorem scan_maximal (A : Items n) (l : List (Fin n)) (G : Items n)
    (hs : A ∪ G ⊆ seen) (hl : ∀ x ∈ l, x ∈ seen) :
    let H := ((scan A l G).run M seen).1
    G ⊆ H ∧ H ⊆ G ∪ l.toFinset ∧
      ∀ x ∈ l, x ∉ H → M.indep (insert x (A ∪ H)) ≠ true := by
  induction l generalizing G with
  | nil => simp [scan, Test.run]
  | cons x xs ih =>
    have hx := hl x (by simp)
    have ht : ∀ y ∈ xs, y ∈ seen := fun y hy => hl y (List.mem_cons_of_mem _ hy)
    have hi := insert_subset hx hs
    simp only [scan, Test.run, inter_eq_left.mpr hi, List.toFinset_cons, union_insert]
    split
    next yes =>
      obtain ⟨sub, up, dep⟩ := ih (insert x G) (by rw [union_insert]; exact hi) ht
      refine ⟨(subset_insert _ _).trans sub, by rwa [insert_union] at up, ?_⟩
      intro y hy hy'
      rcases List.mem_cons.mp hy with rfl | h
      · exact (hy' (sub (mem_insert_self _ _))).elim
      · exact dep y h hy'
    next no =>
      obtain ⟨sub, up, dep⟩ := ih G hs ht
      refine ⟨sub, up.trans (subset_insert _ _), ?_⟩
      intro y hy hy'
      rcases List.mem_cons.mp hy with rfl | h
      · exact fun hi' => no (M.hereditary (insert_subset_insert _ (union_subset_union Subset.rfl sub)) hi')
      · exact dep y h hy'

theorem ordered_mem (S : Items n) (v : Fin n → ℝ) (x : Fin n) :
    x ∈ ordered S v ↔ x ∈ S := by simp [ordered]

/-- Greedy scan lemma (a) for the oracle computation, also when the
interpreter has seen a larger set than the calendar being reconstructed. -/
theorem nominee_basis (A S : Items n) (v : Fin n → ℝ) (hA : A ⊆ S)
    (hs : S ⊆ seen) (hi : M.indep A = true) :
    let G := ((nominees A S v).run M seen).1
    G ⊆ S \ A ∧ Basis M S (A ∪ G) ∧ G.card = M.rank S - A.card := by
  let l := ordered (S \ A) v
  let G := ((scan A l ∅).run M seen).1
  have hl : ∀ x ∈ l, x ∈ seen :=
    fun x hx => hs (mem_sdiff.mp ((ordered_mem _ _ _).mp hx)).1
  have ha : A ∪ ∅ ⊆ seen := by simpa using hA.trans hs
  obtain ⟨_, hu, hd⟩ := scan_maximal M seen A l ∅ ha hl
  have hG : G ⊆ S \ A := by
    intro x hx
    have h := hu hx
    simpa [l, ordered_mem] using h
  have hb : Basis M S (A ∪ G) := by
    refine ⟨union_subset hA (hG.trans sdiff_subset),
      scan_indep M seen A l ∅ (by simpa) ha hl, ?_⟩
    intro x hx hn
    have hxA : x ∉ A := fun h => hn (mem_union_left _ h)
    have hxG : x ∉ G := fun h => hn (mem_union_right _ h)
    exact hd x ((ordered_mem _ _ _).mpr (mem_sdiff.mpr ⟨hx,hxA⟩)) hxG
  have dis : Disjoint A G :=
    disjoint_left.mpr fun _ ha hg => (mem_sdiff.mp (hG hg)).2 ha
  refine ⟨hG, hb, ?_⟩
  rw [← hb.card, card_union_of_disjoint dis, Nat.add_sub_cancel_left]
  rfl

end Arrival
end Secretary
