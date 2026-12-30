import Secretary.StopOrder

/-! The winners with strictly positive gain depend only on the
positive-gain candidates. A previously proposed element has zero gain. -/
open Finset SubmodularSecretary MeasureTheory
namespace Secretary.RankStop
noncomputable section
open Profiles
variable {n k : ℕ}


variable (f : Objective n) (A P : Items n) (ℓ : ℕ)

def livePool := P.filter fun x => 0 < profit f A x

def live := winners ℓ (livePool f A P) (profit f A)

theorem live_card : (live f A P ℓ).card ≤ ℓ := winners_card _ _ _

theorem live_mem (i : Fin n) (hi : i ∈ live f A P ℓ) : i ∈ P ∧ 0 < profit f A i :=
  mem_filter.mp (winners_subset _ _ _ hi)

theorem live_restrict {S : Items n} (hs : S ⊆ P) (i : Fin n) (hi : i ∈ S)
    (hw : i ∈ live f A P ℓ) : i ∈ live f A S ℓ :=
  winner_restrict (filter_subset_filter _ hs)
    (mem_filter.mpr ⟨hi,(live_mem f A P ℓ i hw).2⟩) hw

theorem profit_before (first : Bool) (h : first = true → A = ∅)
    (i : Fin n) (hi : 0 < profit f A i) (j : Fin n) :
    Arrival.before (score f A first) i j ↔ Arrival.before (profit f A) i j := by
  cases first
  · rfl
  rw [h rfl] at hi ⊢
  simp only [score,ite_true,profit,Finset.insert_empty,Arrival.before] at hi ⊢
  rcases max_choice (f {i} - f ∅) 0 with hi' | hi'
  · rw [hi'] at hi ⊢
    rcases le_total (f {j} - f ∅) 0 with hj|hj
    · rw [max_eq_right hj]
      exact iff_of_true (Or.inl (by linarith)) (Or.inl hi)
    · rw [max_eq_left hj,sub_lt_sub_iff_right,sub_left_inj]
  · exact False.elim (hi.ne hi'.symm)

theorem profit_le_before (i j : Fin n)
    (h : ¬Arrival.before (profit f A) i j) : profit f A i ≤ profit f A j :=
  le_of_not_gt fun he => h (Or.inl he)

open scoped Classical

theorem nominees_live (e : Stop) (s : State n) (hc : Clean f s univ)
    (first : Bool) (h : first = true → s.bought = ∅) :
    (nominees f e P s first).filter (fun i => 0 < profit f s.bought i) =
      live f s.bought P e.rank := by
  have hs (i) (hi : 0 < profit f s.bought i) : i ∉ s.seen :=
    fun he => hi.ne' (hc.2.2 i he)
  ext i
  by_cases hi : 0 < profit f s.bought i
  · have he : ahead (score f s.bought first) (P \ s.seen) i =
        ahead (profit f s.bought) (livePool f s.bought P) i := by
      ext j
      simp only [ahead,mem_filter,mem_sdiff,livePool,profit_before f s.bought first h i hi]
      by_cases hj : Arrival.before (profit f s.bought) i j
      · simp [hj]
      have hp := hi.trans_le (profit_le_before f s.bought i j hj)
      simp [hp,hs j hp]
    simp [nominees,live,winners_iff,he,hi,hs i hi,livePool]
  · exact iff_of_false (fun ha => hi (mem_filter.mp ha).2)
      (fun ha => hi (live_mem _ _ _ _ _ ha).2)

end
end Secretary.RankStop
