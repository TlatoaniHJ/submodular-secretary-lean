import Secretary.RingAugCorrection

/-! The ordered potential at one height. We evaluate the contraction
toll with the current label released from the future options. -/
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

variable (H J K : Items n → Items n)

theorem pool_sub {q : State n} {T : Items n} (h : J q.2 ⊆ K q.2) :
    pool H J q T ⊆ pool H K q T :=
  Finset.inter_subset_inter (Finset.union_subset_union Finset.Subset.rfl h) Finset.Subset.rfl

theorem aug_contraction {q : State n} {S : Items n} (hq : Valid M q) (hs : q.1 ⊆ S)
    (h : J q.2 ⊆ K q.2) (T : Items n) (c : Fin n) :
    poolRank M H J q T ≤ (M.rank ((purchase M f S c q).1 ∪ pool H J q T) : ℝ) -
      (purchase M f S c q).1.card + toll M f H K q S T c := by
  unfold poolRank toll purchase
  by_cases hm : c ∈ choices M f S q
  · obtain ⟨_,hn⟩ := Finset.mem_sdiff.mp ((Arrival.nominee_basis M S q.1 S
      (fun j => f (insert j q.2)) hs Finset.Subset.rfl hq.2).1 hm)
    simp only [hm,true_and,↓reduceIte,Finset.card_insert_of_notMem hn,Finset.insert_union,
      Nat.cast_add,Nat.cast_one,spanned]
    have hx := M.rank_mono (Finset.subset_insert c (q.1 ∪ pool H J q T))
    split
    · rify at hx
      linarith only [hx]
    next he =>
      have hr := M.rank_increment (Finset.union_subset_union (Finset.Subset.refl q.1)
        (pool_sub H J K (q:=q) (T:=T) h)) {c}
      rw [Finset.union_singleton,Finset.union_singleton] at hr
      have hx' := M.rank_mono (Finset.subset_insert c (q.1 ∪ pool H K q T))
      have hh : M.rank (q.1 ∪ pool H J q T) + 1 ≤ M.rank (insert c (q.1 ∪ pool H J q T)) := by
        omega
      rify at hh
      linarith only [hh]
  simp [hm]

variable (O : Items n) (d : Fin n → ℝ)

def orderedLayer (U : Items n) (v : ℝ) (A : Items n) := above O (orderedWeight f O d U A) v

variable {f O d}

theorem orderedLayer_sub (hf : Submodular f) (hd : Caps f O d) (U : Items n) (v : ℝ) (A : Items n) :
    orderedLayer f O d U v A ⊆ owners f d v A := by
  intro i hi
  obtain ⟨_,hp,h⟩ := Finset.mem_filter.mp hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp,h.trans (ordered_range hf hd U A i).2⟩

theorem orderedLayer_grows (hf : Submodular f) (hd : Caps f O d)
    (U : Items n) (v : ℝ) (A : Items n) (c : Fin n) :
    orderedLayer f O d (insert c U) v A ⊆ orderedLayer f O d U v A := by
  intro i hi
  obtain ⟨hm,hp,h⟩ := Finset.mem_filter.mp hi
  exact Finset.mem_filter.mpr ⟨hm,hp,h.trans (ordered_release O d hf hd.nonneg U A c i)⟩

theorem orderedLayer_stored (hf : Submodular f) (hd : Caps f O d) (ho : M.indep O = true)
    (U : Items n) (v : ℝ) (l : Record n) (T : Items n) :
    orderedLayer f O d U v (runList M f l).2 ∩ T ⊆ stored M f (owners f d v) l T :=
  Finset.Subset.trans (Finset.inter_subset_inter (orderedLayer_sub hf hd U v _) Finset.Subset.rfl)
    (stored_live M f _ (band_conditions M hf hd ho v).owner l T)

theorem pool_split (l : Record n) (T : Items n) :
    pool H J (runList M f l) T = live M f J l T ∪ live M f H l T := by
  simp only [pool,live,Finset.union_inter_distrib_right,Finset.union_comm]

theorem aug_step (hf : Submodular f) (hd : Caps f O d) (ho : M.indep O = true)
    (U : Items n) (v : ℝ) (b : Bool) {l : Record n} {a : Items n × Fin n} {T : Items n}
    (hl : Growing (l ++ [a])) (ht : a.1 ⊆ T) (ha : a.2 ∈ a.1) :
    let J₀ := orderedLayer f O d (insert a.2 U) v
    let J₁ := orderedLayer f O d U v
    let Q := live M f J₀ l T
    let Q' := live M f J₁ (l ++ [a]) T
    let H := exteriors f d v
    let D := correction M f H (owners f d v) b
    poolRank M H J₀ (runList M f l) T - D l T Q ≤
      poolRank M H J₁ (runList M f (l ++ [a])) T - D (l ++ [a]) T Q' +
        toll M f H J₁ (runList M f l) a.1 T a.2 + ((Q \ Q').erase a.2).card := by
  intro J₀ J₁ Q Q' H D
  obtain ⟨hq,hs⟩ := run_valid M f hl.snoc.1 hl.snoc.2
  have e : runList M f (l ++ [a]) = purchase M f a.1 a.2 (runList M f l) := by
    rw [run_snoc,serve,ite_eq_left ha]
  obtain ⟨hv,ht'⟩ := purchase_valid M f hq hs a.2
  rw [← e] at hv ht'
  have he := ht'.trans (Finset.insert_subset (ht ha) (hs.trans ht))
  have hg := orderedLayer_grows hf hd U v (runList M f l).2 a.2
  have hp : a.2 ∈ (runList M f (l ++ [a])).1 ∨ Q ⊆ Q' := by
    unfold Q Q' live
    rw [e,purchase]
    split
    · exact .inl (Finset.mem_insert_self _ _)
    exact .inr (Finset.inter_subset_inter hg Finset.Subset.rfl)
  have hc := band_conditions M hf hd ho v
  have h₁ := correction_step M f H _ hc.exterior hc.indep hv.2 he
    (orderedLayer_stored M hf hd ho (insert a.2 U) v l T)
    (orderedLayer_stored M hf hd ho U v (l ++ [a]) T) hp b
  have h₂ := aug_contraction M f H J₀ J₁ hq hs hg T a.2
  rw [← e,pool_split] at h₂
  simp only [poolRank,pool_split] at h₂ ⊢
  change (M.rank ((runList M f (l ++ [a])).1 ∪ (Q ∪ live M f H l T)) : ℝ) - D l T Q ≤
    (M.rank ((runList M f (l ++ [a])).1 ∪ (Q' ∪ live M f H (l ++ [a]) T)) : ℝ) -
      D (l ++ [a]) T Q' + ((Q \ Q').erase a.2).card at h₁
  linarith only [h₁,h₂]

end
end Secretary.General.Forecast.Rings
