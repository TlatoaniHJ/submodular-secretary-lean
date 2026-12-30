import Secretary.Posterior

/-! The spanning-time oracle returns exactly the endpoint of the extra
unit of rank caused by inserting an unseen, nonloop element. -/
open Finset
namespace Secretary
variable {n : ℕ} {M : Constraint n} {S B : Items n} {e x : Fin n}

theorem Basis.add (h : Basis M S B) (x : Fin n) :
    Basis M (insert x S) (if M.indep (insert x B) then insert x B else B) := by
  split
  next yes =>
    refine ⟨insert_subset_insert _ h.1,yes,?_⟩
    intro y hy hb hi
    obtain ⟨hne,hb⟩ := not_or.mp (mt mem_insert.mpr hb)
    exact h.2.2 y ((mem_insert.mp hy).resolve_left hne) hb
      (M.hereditary (insert_subset_insert _ (subset_insert _ _)) hi)
  next no =>
    refine ⟨h.1.trans (subset_insert _ _),h.2.1,?_⟩
    intro y hy hb
    rcases mem_insert.mp hy with rfl|hy
    · exact no
    · exact h.2.2 y hy hb

theorem Basis.rank_add (h : Basis M S B) (he : e ∉ S) :
    M.rank (insert e S) = M.rank S + if M.indep (insert e B) then 1 else 0 := by
  rw [← (h.add e).card]
  split
  · rw [card_insert_of_notMem (fun hb => he (h.1 hb)),h.card]
  · exact h.card

theorem Basis.closed_above {T : Items n} (h : Basis M S B) (hst : S ⊆ T)
    (he : e ∉ T) (hi : M.indep (insert e B) ≠ true) :
    M.rank (insert e T) = M.rank T := by
  obtain ⟨_,d,_⟩ := Arrival.nominee_basis M T ∅ T (fun _ => 0) (empty_subset _) Subset.rfl M.empty
  rw [d.rank_add he,ite_eq_right (fun h' => hi (d.restrict_extension h hst he h')),Nat.add_zero]

namespace Arrival
noncomputable section
variable (M : Constraint n) (seen : Items n) (e : Fin n) (τ : Fin n → ℝ) (t : ℝ)

theorem span_mem (l : List (Fin n)) (B : Items n) :
    let r := ((spanTime e τ t l B).run M seen).1
    r = t ∨ ∃ x ∈ l, r = τ x := by
  induction l generalizing B with
  | nil => exact Or.inl rfl
  | cons x xs ih =>
    simp only [spanTime, Test.run]
    split <;> split
    · rcases ih (insert x B) with he|⟨y,hy,he⟩
      · exact Or.inl he
      · exact Or.inr ⟨y,List.mem_cons_of_mem _ hy,he⟩
    · exact Or.inr ⟨x,by simp,rfl⟩
    · rcases ih B with he|⟨y,hy,he⟩
      · exact Or.inl he
      · exact Or.inr ⟨y,List.mem_cons_of_mem _ hy,he⟩
    · exact Or.inr ⟨x,by simp,rfl⟩

def appeared (τ : Fin n → ℝ) (w : ℝ) (l : List (Fin n)) :=
  l.toFinset.filter (fun x => τ x ≤ w)

theorem span_prefix (l : List (Fin n)) (w : ℝ) (hw : w < t)
    (hord : l.Pairwise (fun x y => τ x ≤ τ y))
    (S B : Items n) (hB : Basis M S B) (hfree : M.indep (insert e B) = true)
    (hs : S ∪ l.toFinset ⊆ seen) (he : e ∉ S ∪ l.toFinset) (he' : e ∈ seen) :
    let U := S ∪ appeared τ w l
    M.rank (insert e U) = M.rank U +
      if w < ((spanTime e τ t l B).run M seen).1 then 1 else 0 := by
  induction l generalizing S B with
  | nil => simpa [appeared,spanTime,Test.run,hw,hfree] using
      hB.rank_add (e := e) (by simpa using he)
  | cons x xs ih =>
    rw [List.toFinset_cons,union_insert,← insert_union] at hs he
    obtain ⟨hord,hxs⟩ := List.pairwise_cons.mp hord
    let B' := if M.indep (insert x B) then insert x B else B
    have hb : Basis M (insert x S) B' := hB.add x
    have hx : insert x S ⊆ seen := subset_union_left.trans hs
    have h1 : insert x B ⊆ seen := (insert_subset_insert _ hB.1).trans hx
    have h2 : insert e B' ⊆ seen := insert_subset he' (hb.1.trans hx)
    have hr : ((spanTime e τ t (x::xs) B).run M seen).1 =
        if M.indep (insert e B') then ((spanTime e τ t xs B').run M seen).1 else τ x := by
      simp only [spanTime,Test.run,inter_eq_left.mpr h1]
      change ((if M.indep (insert e B' ∩ seen) then spanTime e τ t xs B'
        else Test.done (τ x)).run M seen).1 = _
      rw [inter_eq_left.mpr h2]
      split <;> rfl
    dsimp only
    rw [hr]
    by_cases hwx : τ x ≤ w
    · have hv : S ∪ appeared τ w (x::xs) = insert x S ∪ appeared τ w xs := by
        simp [appeared,filter_insert,hwx,union_insert,insert_union]
      rw [hv]
      split
      next hy => exact ih hxs _ _ hb hy hs he
      next hn =>
        have he0 : e ∉ insert x S ∪ appeared τ w xs :=
          fun h => he (union_subset_union Subset.rfl (filter_subset _ _) h)
        rw [ite_eq_right (not_lt.mpr hwx),Nat.add_zero]
        exact hb.closed_above subset_union_left he0 hn
    · have hv : appeared τ w (x::xs) = ∅ := by
        ext y
        simp only [appeared,mem_filter,List.mem_toFinset,List.mem_cons,notMem_empty,iff_false]
        rintro ⟨rfl|hy,hy'⟩
        · exact hwx hy'
        · exact hwx ((hord y hy).trans hy')
      have hl : w < ((spanTime e τ t xs B').run M seen).1 := by
        rcases span_mem M seen e τ t xs B' with heq|⟨y,hy,heq⟩
        · rwa [heq]
        · rw [heq]; exact (lt_of_not_ge hwx).trans_le (hord y hy)
      have hs0 : e ∉ S := fun h => he (mem_union_left _ (mem_insert_of_mem h))
      rw [hv,union_empty,hB.rank_add hs0,ite_eq_left hfree,ite_eq_left]
      split
      · exact hl
      · exact lt_of_not_ge hwx

def sigma (S : Items n) :=
  ((spanTime e τ t (ordered S (-τ)) ∅).run M seen).1

theorem sigma_le (S : Items n) (ht : ∀ x ∈ S, τ x ≤ t) : sigma M seen e τ t S ≤ t := by
  unfold sigma
  rcases span_mem M seen e τ t (ordered S (-τ)) ∅ with heq|⟨x,hx,heq⟩
  · exact heq.le
  · exact heq.le.trans (ht x ((ordered_mem _ _ _).mp hx))

theorem sigma_rank (S : Items n) (w : ℝ) (hw : w < t)
    (he : e ∉ S) (hs : S ⊆ seen) (he' : e ∈ seen) (hi : M.indep {e} = true) :
    let U := S.filter (fun x => τ x ≤ w)
    M.rank (insert e U) = M.rank U + if w < sigma M seen e τ t S then 1 else 0 := by
  have hl : (ordered S (-τ)).toFinset = S := by ext; simp [ordered_mem]
  have ho : (ordered S (-τ)).Pairwise (fun x y => τ x ≤ τ y) := by
    apply (ordered_pairwise S (-τ)).imp
    intro x y h
    simp only [before,Pi.neg_apply,neg_lt_neg_iff,neg_inj] at h
    exact h.elim (fun h => h.le) (fun h => h.1.le)
  have hb : Basis M ∅ ∅ := ⟨Subset.rfl,M.empty,fun _ hy => by cases hy⟩
  simpa only [empty_union,appeared,hl,sigma] using!
    span_prefix M seen e τ t _ w hw ho ∅ ∅ hb hi (by simpa [hl]) (by simpa [hl]) he'

end
end Arrival
end Secretary
