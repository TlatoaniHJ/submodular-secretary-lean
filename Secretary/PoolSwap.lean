import Secretary.PoolTotal

/-! A swap argument turns an exchangeable order of a fixed pool into
the uniform prefix law used by the greedy comparison. -/
open Finset SubmodularSecretary
namespace Secretary.RankStop
noncomputable section
variable {n : ℕ} {Ω : Type} [Fintype Ω] {T G : Items n}

def exchangeable (T : Items n) (w : Ω → ℝ) (d : Ω → List (Fin n)) : Prop :=
  ∀ i ∈ T, ∀ r ∈ T, ∀ F : List (Fin n) → ℝ,
    (∑ ω, w ω * F ((d ω).map (Equiv.swap i r))) = ∑ ω, w ω * F (d ω)

def poolEvent (j : ℕ) (i r : Fin n) (l : List (Fin n)) : Prop :=
  l[j]? = some i ∧ i ∉ l.take j ∧ r ∉ l.take j

instance (j : ℕ) (i r : Fin n) (l : List (Fin n)) : Decidable (poolEvent j i r l) := by
  unfold poolEvent
  infer_instance

def eventPay (j : ℕ) (i r : Fin n) (F : List (Fin n) → ℝ) (l : List (Fin n)) :=
  if poolEvent j i r l then F (l.take j) else 0

theorem eventPay_swap (j : ℕ) (i r : Fin n) (F : List (Fin n) → ℝ) (l : List (Fin n)) :
    eventPay j i r F (l.map (Equiv.swap i r)) = eventPay j r i F l := by
  have he : poolEvent j i r (l.map (Equiv.swap i r)) ↔ poolEvent j r i l := by
    simp only [poolEvent,← List.map_take,List.mem_map,← Equiv.eq_symm_apply,Equiv.symm_swap,
      Equiv.swap_apply_left,Equiv.swap_apply_right,exists_eq_right,List.getElem?_map]
    cases l[j]? <;> simp [← Equiv.eq_symm_apply]
  simp only [eventPay,he]
  split
  next h =>
    rw [← List.map_take]
    have h' : (l.take j).map (Equiv.swap i r) = l.take j := by
      refine (List.map_congr_left (g := id) ?_).trans (List.map_id _)
      intro a ha
      exact Equiv.swap_apply_of_ne_of_ne (fun e => h.2.2 (e ▸ ha)) (fun e => h.2.1 (e ▸ ha))
    rw [h']
  · rfl

theorem poolEvent_next (j : ℕ) {l : List (Fin n)} (hl : l.Nodup) (hj : j < l.length) :
    l[j] ∉ l.take j := by
  have hn : (l.take (j+1)).Nodup := hl.take
  rw [List.take_succ_eq_append_getElem hj] at hn
  exact fun h => (List.nodup_append.mp hn).2.2 _ h _ (List.mem_singleton_self _) rfl

theorem eventPay_sum {l : List (Fin n)} (hl : l.Nodup) (ht : l.toFinset = T)
    {j : ℕ} (hj : j < T.card) (r : Fin n) (F : Fin n → List (Fin n) → ℝ) :
    (∑ i ∈ T, eventPay j i r (F i) l) =
      if r ∉ l.take j then F (l[j]'(by
        rw [← ht,List.toFinset_card_of_nodup hl] at hj; exact hj)) (l.take j) else 0 := by
  have hp : j < l.length := by rwa [← ht,List.toFinset_card_of_nodup hl] at hj
  have hi : l[j] ∈ T := ht ▸ List.mem_toFinset.mpr (List.getElem_mem hp)
  rw [sum_eq_single_of_mem _ hi]
  · simp [eventPay,poolEvent,poolEvent_next j hl hp]
  · intro a _ ha
    simp [eventPay,poolEvent,List.getElem?_eq_getElem hp,Ne.symm ha]

theorem pool_prefix {l : List (Fin n)} (hl : l.Nodup) (ht : l.toFinset = T)
    {j : ℕ} (hj : j ≤ T.card) :
    (l.take j).toFinset ⊆ T ∧ (l.take j).toFinset.card = j := by
  rw [← ht,List.toFinset_card_of_nodup hl] at hj
  rw [← ht,List.toFinset_card_of_nodup hl.take,List.length_take,min_eq_left hj]
  exact ⟨fun i h => List.mem_toFinset.mpr (List.take_subset _ _ (List.mem_toFinset.mp h)),rfl⟩

theorem pool_sum_candidates {l : List (Fin n)} (hl : l.Nodup) (ht : l.toFinset = T)
    {j : ℕ} (hj : j < T.card) (F : List (Fin n) → ℝ) :
    (∑ r ∈ T, ∑ i ∈ T, eventPay j i r (fun p => F (p ++ [r])) l) =
      ∑ r ∈ T \ (l.take j).toFinset, F (l.take j ++ [r]) := by
  simp only [eventPay_sum hl ht hj _ (fun _ p => F (p ++ [_]))]
  rw [sdiff_eq_filter,sum_filter]
  simp

theorem pool_sum_current {l : List (Fin n)} (hl : l.Nodup) (ht : l.toFinset = T)
    {j : ℕ} (hj : j < T.card) (F : List (Fin n) → ℝ) :
    (∑ r ∈ T, ∑ i ∈ T, eventPay j i r (fun p => F (p ++ [i])) l) =
      ↑(T.card-j) * F (l.take (j+1)) := by
  have hp : j < l.length := by rwa [← ht,List.toFinset_card_of_nodup hl] at hj
  obtain ⟨ha,hb⟩ := pool_prefix hl ht hj.le
  have hs : T.filter (fun i => i ∉ l.take j) = T \ (l.take j).toFinset := by ext; simp
  simp only [eventPay_sum hl ht hj _ (fun i p => F (p ++ [i]))]
  rw [← sum_filter,hs,sum_const,nsmul_eq_mul,card_sdiff_of_subset ha,hb,
    List.take_succ_eq_append_getElem hp]


end
end Secretary.RankStop
