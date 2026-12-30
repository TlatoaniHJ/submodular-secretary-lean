import Secretary.SampleTree

/-! Executing the test against stored scores gives exactly the greedy
update on the first k qualifying positive-gain arrivals. -/
open Finset SubmodularSecretary
namespace Secretary.RankStop
noncomputable section
variable {n : ℕ} {Ω : Type} [Fintype Ω] {T G : Items n}
open GeneralEveryK
open scoped Classical
variable (b k : ℕ) (f : Objective n)

def positives (b : ℕ) (base : ℝ) (s : Fin n → ℝ) (S : Items n) :=
  (qualifies s b S).filter fun i => base < s i

def positiveList (b : ℕ) (f : Objective n) (S : Items n) (l : List (Fin n)) :=
  l.filter fun i => decide (i ∈ positives b (f ∅) (fun x => f {x}) S)

theorem passes_cache (S : Items n) (g : Fin n → ℝ)
    (hg : ∀ i ∈ S, g i = f {i}) (i : Fin n) :
    passes b (f ∅) (Function.update g i (f {i})) S i ↔
      i ∈ positives b (f ∅) (fun x => f {x}) S := by
  have he : ahead (Function.update g i (f {i})) S i =
      ahead (fun x => f {x}) S i := by
    apply filter_congr
    intro j hj
    have hj' : Function.update g i (f {i}) j = f {j} := by
      by_cases h : j = i
      · simp [h]
      simp [h,hg j hj]
    simp only [Arrival.before,hj',Function.update_self]
  simp only [passes,positives,qualifies,mem_filter,he,Function.update_self]
  tauto

def afterSample (S : Items n) (g : Fin n → ℝ) (h : List (Fin n)) :=
  (⟨0,S,g,h.length,f ∅,f (poolBuy f (h.take k))⟩ : SampleState n)

theorem qualifying_step (S : Items n) (g : Fin n → ℝ)
    (hg : ∀ i ∈ S, g i = f {i}) (h : List (Fin n)) (i : Fin n) :
    let l := h ++ positiveList b f S [i]
    let A := poolBuy f (h.take k)
    let r := sampleMove b k (afterSample k f S g h) i (f {i}) (f (insert i A))
    r.1 = afterSample k f S g l ∧
      (if r.2 = true ∧ A.card < k then insert i A else A) = poolBuy f (l.take k) := by
  dsimp only
  let A := poolBuy f (h.take k)
  have hc : A.card ≤ h.length := (card_le_card (poolBuy_sub f _)).trans
    ((List.toFinset_card_le _).trans (by simp))
  simp only [sampleMove,afterSample,passes_cache b f S g hg,Nat.lt_irrefl,ite_false,positiveList,
    List.filter_cons,List.filter_nil,decide_eq_true_eq]
  split
  next hi =>
    by_cases hh : h.length < k
    · have ht : k - h.length ≥ 1 := by omega
      have hl : (h ++ [i]).take k = h.take k ++ [i] := by
        rw [List.take_append,List.take_of_length_le (l := [i]) (by simpa using ht)]
      rw [hl,poolBuy_step]
      have he : A.card < k := hc.trans_lt hh
      unfold A at he
      simp only [hh,true_and,he,and_true,List.length_append,List.length_singleton,buy]
      split <;> simp
    · have hl := List.take_append_of_le_length (l₂ := [i]) (le_of_not_gt hh)
      simp [hh,hl]
  · simp

theorem sample_suffix (U : Items n) (u : List (Fin n)) (hu : u.length = U.card)
    (l : List (Fin n)) :
    ∃ g : Fin n → ℝ, (∀ i ∈ u.toFinset, g i = f {i}) ∧
      runList (sampleTree b k n).compile k f U (u ++ l) =
        sampleMachine b k (afterSample k f u.toFinset g (positiveList b f u.toFinset l))
          (u ++ l).length (u ++ l).toFinset
          (poolBuy f ((positiveList b f u.toFinset l).take k)) := by
  induction l using List.reverseRecOn with
  | nil =>
    obtain ⟨g,hg,he⟩ := sample_prefix b k f U u hu.le
    exact ⟨g,hg,by simpa [hu,positiveList,afterSample,poolBuy_empty] using he⟩
  | append_singleton l i ih =>
    obtain ⟨g,hg,he⟩ := ih
    refine ⟨g,hg,?_⟩
    let h := positiveList b f u.toFinset l
    have hs : poolBuy f (h.take k) ⊆ (u ++ l).toFinset := by
      apply (poolBuy_sub _ _).trans
      intro j hj
      apply List.mem_toFinset.mpr
      apply List.mem_append_right
      exact (List.mem_filter.mp (List.take_subset _ _ (List.mem_toFinset.mp hj))).1
    have hv := qualifying_step b k f u.toFinset g hg h i
    dsimp only at hv
    have ht : (u ++ l ++ [i]).toFinset = insert i (u ++ l).toFinset := by
      rw [List.toFinset_append (l := u ++ l)]
      simp
    have hh : positiveList b f u.toFinset (l ++ [i]) = h ++ positiveList b f u.toFinset [i] :=
      List.filter_append _ _
    unfold h at hh hv hs
    unfold runList at he ⊢
    rw [← List.append_assoc, List.foldl_append,List.foldl_cons,List.foldl_nil,
      he,sample_advance _ _ _ _ _ _ _ hs]
    dsimp only
    rw [hv.1,hv.2,← hh,ht]
    simp [Nat.add_assoc]

theorem sample_run (U : Items n) (u l : List (Fin n)) (hu : u.length = U.card) :
    (runList (sampleTree b k n).compile k f U (u ++ l)).accepted =
        poolBuy f ((positiveList b f u.toFinset l).take k) ∧
      (runList (sampleTree b k n).compile k f U (u ++ l)).memory.2 = 2*(u ++ l).length+1 := by
  obtain ⟨_,_,he⟩ := sample_suffix b k f U u hu l
  rw [he]
  exact ⟨rfl,rfl⟩

theorem sample_queries (U : Items n) (π : Equiv.Perm (Fin n)) :
    (sampleTree b k n).queries k f U π = 2*n+1 := by
  let l := (List.finRange n).map π
  have he : l.length = n := by simp [l]
  have hu : (l.take U.card).length = U.card := by
    rw [List.length_take,he,min_eq_left ((card_le_univ U).trans (by simp))]
  have h := (sample_run b k f U _ (l.drop U.card) hu).2
  rw [List.take_append_drop,he] at h
  exact h


end
end Secretary.RankStop
