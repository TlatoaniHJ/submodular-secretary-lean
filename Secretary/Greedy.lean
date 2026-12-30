import Secretary.Basis

/-! Prefix bases for the actual greedy oracle program. In particular, deleting
competitors preserves the nomination of every retained winner. -/
open Finset
namespace Secretary
variable {n : ℕ} {M : Constraint n}

/-- A successful extension of a basis remains possible after restricting
the ground set, even when the two chosen bases are unrelated. -/
theorem Basis.restrict_extension {S T B D : Items n} {x : Fin n}
    (h : Basis M S B) (d : Basis M T D) (ts : T ⊆ S) (hx : x ∉ S)
    (hi : M.indep (insert x B) = true) : M.indep (insert x D) = true := by
  obtain ⟨_, e, _⟩ := Arrival.nominee_basis M S D S (fun _ => 0) (d.1.trans ts) Subset.rfl d.2.1
  have hbig : (D ∪ ((Arrival.nominees D S (fun _ => 0)).run M S).1).card <
      (insert x B).card := by
    rw [e.card, card_insert_of_notMem (fun hb => hx (h.1 hb)), h.card]
    exact Nat.lt_succ_self _
  obtain ⟨y, hy, hey⟩ := M.exchange e.2.1 hi hbig
  obtain ⟨hy', hy''⟩ := mem_sdiff.mp hy
  rcases mem_insert.mp hy' with rfl | hyB
  · exact M.hereditary (insert_subset_insert _ subset_union_left) hey
  · exact (e.2.2 y (h.1 hyB) hy'' hey).elim

namespace Arrival
noncomputable section
variable (M : Constraint n) (seen A : Items n)

def before (v : Fin n → ℝ) (x y : Fin n) : Prop :=
  v y < v x ∨ (v x = v y ∧ x ≤ y)

theorem before_antisymm {v : Fin n → ℝ} {x y : Fin n}
    (h : before v x y) (g : before v y x) : x = y := by
  rcases h with h|⟨h,h'⟩ <;> rcases g with g|⟨g,g'⟩
  · exact (lt_asymm h g).elim
  · exact (h.ne g).elim
  · exact (g.ne h).elim
  · exact le_antisymm h' g'

theorem ordered_pairwise (S : Items n) (v : Fin n → ℝ) :
    (ordered S v).Pairwise (before v) := by
  let cmp := fun i j => decide (v j < v i ∨ (v i = v j ∧ i ≤ j))
  have ht : ∀ i j k, cmp i j = true → cmp j k = true → cmp i k = true := by
    simp only [cmp, decide_eq_true_eq]
    rintro i j k (h | ⟨h,hi⟩) (g | ⟨g,gi⟩)
    · exact Or.inl (g.trans h)
    · exact Or.inl (g ▸ h)
    · exact Or.inl (h.symm ▸ g)
    · exact Or.inr ⟨h.trans g, hi.trans gi⟩
  have htot : ∀ i j, (cmp i j || cmp j i) = true := by
    simp only [cmp, Bool.or_eq_true, decide_eq_true_eq]
    intro i j
    rcases lt_trichotomy (v i) (v j) with h|h|h
    · exact Or.inr (Or.inl h)
    · rcases le_total i j with g|g
      · exact Or.inl (Or.inr ⟨h,g⟩)
      · exact Or.inr (Or.inr ⟨h.symm,g⟩)
    · exact Or.inl (Or.inl h)
  exact (List.pairwise_mergeSort ht htot S.toList).imp
    (fun {_ _} h => of_decide_eq_true h)

theorem ordered_nodup (S : Items n) (v : Fin n → ℝ) : (ordered S v).Nodup :=
  (List.mergeSort_perm _ _).nodup_iff.mpr S.nodup_toList

def selected (l : List (Fin n)) := ((scan A l ∅).run M seen).1

theorem scan_append (l r : List (Fin n)) (G : Items n) :
    ((scan A (l ++ r) G).run M seen).1 =
    ((scan A r ((scan A l G).run M seen).1).run M seen).1 := by
  induction l generalizing G with
  | nil => rfl
  | cons x l ih => simp only [List.cons_append, scan, Test.run, ih]

theorem selected_basis (l : List (Fin n)) (ha : A ⊆ seen) (hi : M.indep A = true)
    (hl : ∀ x ∈ l, x ∈ seen) :
    selected M seen A l ⊆ l.toFinset ∧
    Basis M (A ∪ l.toFinset) (A ∪ selected M seen A l) := by
  have ha' : A ∪ ∅ ⊆ seen := by simpa
  obtain ⟨_,hu,hd⟩ := scan_maximal M seen A l ∅ ha' hl
  have sub : selected M seen A l ⊆ l.toFinset := by simpa [selected] using hu
  refine ⟨sub, union_subset_union Subset.rfl sub,
    scan_indep M seen A l ∅ (by simpa) ha' hl, ?_⟩
  intro x hx hx'
  rcases mem_union.mp hx with h|h
  · exact (hx' (mem_union_left _ h)).elim
  · exact hd x (List.mem_toFinset.mp h) (fun g => hx' (mem_union_right _ g))

theorem chosen_iff (l r : List (Fin n)) (x : Fin n)
    (ha : A ⊆ seen) (hi : M.indep A = true)
    (hd : (l ++ x :: r).Nodup) (hl : ∀ y ∈ l ++ x :: r, y ∈ seen) :
    x ∈ selected M seen A (l ++ x :: r) ↔
      M.indep (insert x (A ∪ selected M seen A l)) = true := by
  have hxl : x ∉ l := fun h => (List.nodup_append.mp hd).2.2 x h x (by simp) rfl
  have hxr := (List.nodup_cons.mp (List.nodup_append.mp hd).2.1).1
  have hx := hl x (by simp)
  have hr : ∀ y ∈ r, y ∈ seen := fun y hy => hl y (by simp [hy])
  have hs := (selected_basis M seen A l ha hi
    (fun y hy => hl y (List.mem_append_left _ hy))).1
  have hs' : A ∪ selected M seen A l ⊆ seen := union_subset ha
    (fun _ h => hl _ (List.mem_append_left _ (List.mem_toFinset.mp (hs h))))
  have he := inter_eq_left.mpr (insert_subset hx hs')
  unfold selected
  rw [scan_append, scan, Test.run]
  change x ∈ ((scan A r (if M.indep (insert x (A ∪ selected M seen A l) ∩ seen)
    then insert x (selected M seen A l) else selected M seen A l)).run M seen).1 ↔ _
  rw [he]
  split
  next yes =>
    exact iff_of_true ((scan_maximal M seen A r _ (by rw [union_insert]; exact insert_subset hx hs') hr).1
      (mem_insert_self _ _)) yes
  next no =>
    refine iff_of_false (fun hx' => ?_) no
    rcases mem_union.mp ((scan_maximal M seen A r _ hs' hr).2.1 hx') with h|h
    · exact hxl (List.mem_toFinset.mp (hs h))
    · exact hxr (List.mem_toFinset.mp h)

/-- All predecessors in a restricted scan were predecessors in the original.
The common tie-breaking order is essential. -/
theorem predecessors_mono {S T : Items n} {v : Fin n → ℝ} {x : Fin n}
    {l r u w : List (Fin n)} (ts : T ⊆ S)
    (el : ordered S v = l ++ x :: r) (eu : ordered T v = u ++ x :: w) :
    u.toFinset ⊆ l.toFinset := by
  intro y hy
  have h := List.mem_toFinset.mp hy
  have hxy := (List.nodup_append.mp (eu ▸ ordered_nodup T v : (u ++ x :: w).Nodup)).2.2
    y h x (by simp)
  have yx := (List.pairwise_append.mp
    (eu ▸ ordered_pairwise T v : (u ++ x :: w).Pairwise (before v))).2.2 y h x (by simp)
  have ht : y ∈ T := (ordered_mem _ v _).mp (by rw [eu]; simp [h])
  have hs := (ordered_mem _ v _).mpr (ts ht)
  rw [el, List.mem_append, List.mem_cons] at hs
  rcases hs with h|h|h
  · exact List.mem_toFinset.mpr h
  · exact (hxy h).elim
  · have xy := (List.pairwise_cons.mp (List.pairwise_append.mp
      (el ▸ ordered_pairwise S v : (l ++ x :: r).Pairwise (before v))).2.1).1 y h
    exact (hxy (before_antisymm yx xy)).elim

/-- Greedy scans (b) for arbitrary smaller calendars. -/
theorem nominees_restrict {S T : Items n} (v : Fin n → ℝ)
    (ha : A ⊆ T) (ht : T ⊆ S) (hs : S ⊆ seen) (hi : M.indep A = true) :
    ((nominees A S v).run M seen).1 ∩ T ⊆ ((nominees A T v).run M seen).1 := by
  intro x hx
  obtain ⟨hg,hxT⟩ := mem_inter.mp hx
  have hxS := (nominee_basis M seen A S v (ha.trans ht) hs hi).1 hg
  have hx' := mem_sdiff.mpr ⟨hxT, (mem_sdiff.mp hxS).2⟩
  obtain ⟨l,r,el⟩ := List.append_of_mem ((ordered_mem _ v _).mpr hxS)
  obtain ⟨u,w,eu⟩ := List.append_of_mem ((ordered_mem _ v _).mpr hx')
  have hd := ordered_nodup (S \ A) v
  have hd' := ordered_nodup (T \ A) v
  have hl : ∀ y ∈ ordered (S \ A) v, y ∈ seen :=
    fun _ h => hs (mem_sdiff.mp ((ordered_mem _ _ _).mp h)).1
  have hu : ∀ y ∈ ordered (T \ A) v, y ∈ seen :=
    fun _ h => hs (ht (mem_sdiff.mp ((ordered_mem _ _ _).mp h)).1)
  have has := (ha.trans ht).trans hs
  change x ∈ selected M seen A (ordered (S \ A) v) at hg
  change x ∈ selected M seen A (ordered (T \ A) v)
  rw [el] at hg hd hl
  rw [eu] at hd' hu ⊢
  apply (chosen_iff M seen A u w x has hi hd' hu).mpr
  have bl := (selected_basis M seen A l has hi
    (fun y h => hl y (List.mem_append_left _ h))).2
  have bu := (selected_basis M seen A u has hi
    (fun y h => hu y (List.mem_append_left _ h))).2
  have hsub : T \ A ⊆ S \ A := sdiff_subset_sdiff ht Subset.rfl
  have hxl : x ∉ l := fun h => (List.nodup_append.mp hd).2.2 x h x (by simp) rfl
  refine bl.restrict_extension bu (union_subset_union Subset.rfl
    (predecessors_mono hsub el eu)) ?_ ((chosen_iff M seen A l r x has hi hd hl).mp hg)
  simp only [mem_union, List.mem_toFinset, not_or]
  exact ⟨(mem_sdiff.mp hxS).2,hxl⟩

theorem split_score (v : Fin n → ℝ) (z : ℝ) (l : List (Fin n))
    (hl : l.Pairwise (before v)) :
    ∃ p q, l = p ++ q ∧ (∀ x ∈ p, z ≤ v x) ∧ ∀ x ∈ q, v x < z := by
  induction l with
  | nil => exact ⟨[], [], by simp⟩
  | cons x xs ih =>
    obtain ⟨h,ht⟩ := List.pairwise_cons.mp hl
    by_cases hx : z ≤ v x
    · obtain ⟨p,q,eq,hp,hq⟩ := ih ht
      exact ⟨x::p, q, by simp [eq], by simpa using And.intro hx hp, hq⟩
    · refine ⟨[],x::xs,rfl,by simp,?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl|hy
      · exact lt_of_not_ge hx
      · have hv : v y ≤ v x := (h y hy).elim LT.lt.le (fun hh => hh.1.ge)
        exact hv.trans_lt (lt_of_not_ge hx)

/-- Greedy scans (c). Scores may be shifted by the common baseline f(A). -/
theorem nominees_high {S : Items n} (v : Fin n → ℝ) (z : ℝ)
    (ha : A ⊆ S) (hs : S ⊆ seen) (hi : M.indep A = true) :
    let high := fun T : Items n => T.filter (fun x => z ≤ v x)
    Basis M (A ∪ high (S \ A)) (A ∪ high ((nominees A S v).run M seen).1) := by
  obtain ⟨p,q,eq,hp,hq⟩ := split_score v z _ (ordered_pairwise (S \ A) v)
  have hm : ∀ y, y ∈ S \ A ↔ y ∈ p ∨ y ∈ q := by
    intro y
    rw [← ordered_mem _ v, eq, List.mem_append]
  have hl : ∀ y ∈ p, y ∈ seen := fun y h => hs (mem_sdiff.mp ((hm y).mpr (.inl h))).1
  obtain ⟨hsub,hb⟩ := selected_basis M seen A p (ha.trans hs) hi hl
  have he : (S \ A).filter (fun x => z ≤ v x) = p.toFinset := by
    ext x
    rw [mem_filter, hm, List.mem_toFinset]
    exact ⟨fun h => h.1.resolve_right (fun g => (hq x g).not_ge h.2),
      fun h => ⟨Or.inl h,hp x h⟩⟩
  have hx := scan_maximal M seen A q (selected M seen A p)
    (union_subset (ha.trans hs) (fun y h => hl y (List.mem_toFinset.mp (hsub h))))
    (fun y h => hs (mem_sdiff.mp ((hm y).mpr (.inr h))).1)
  have hg : ((nominees A S v).run M seen).1.filter (fun x => z ≤ v x) =
      selected M seen A p := by
    rw [nominees, eq, scan_append]
    ext x
    rw [mem_filter]
    constructor
    · intro h
      exact (mem_union.mp (hx.2.1 h.1)).resolve_right
        (fun g => (hq x (List.mem_toFinset.mp g)).not_ge h.2)
    · exact fun h => ⟨hx.1 h, hp x (List.mem_toFinset.mp (hsub h))⟩
  dsimp only
  rwa [he,hg]

end
end Arrival
end Secretary
