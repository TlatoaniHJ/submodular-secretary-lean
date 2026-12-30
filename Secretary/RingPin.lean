import Secretary.RingOrigin

/-! Keep the same order of all owners across purchases. Already
pinned owners have zero increment, so deleting them from the ordered
list has no effect. This also gives the exact telescope of the losses. -/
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

variable (O : Items n) (d : Fin n → ℝ)

theorem ignore_pinned (U A J : Items n) :
    Forecast.capped f d U A J = Forecast.capped f d U A (J \ A) := by
  have he (X : Items n) (h : A ⊆ X) : loss d (J \ A) X = loss d J X := by
    have hh : (J \ A) \ X = J \ X := by
      ext i
      simp only [Finset.mem_sdiff]
      exact ⟨fun p => ⟨p.1.1,p.2⟩,fun p => ⟨⟨p.1,fun hi => p.2 (h hi)⟩,p.2⟩⟩
    rw [loss,loss,hh]
  apply le_antisymm
  · obtain ⟨X,hx,hb,ha⟩ := capped_min f d U A (J \ A)
    rw [ha,he _ hx]
    exact test f d _ hx hb
  obtain ⟨X,hx,hb,ha⟩ := capped_min f d U A J
  rw [ha,← he _ hx]
  exact test f d _ hx hb

theorem ordered_fixed (U A : Items n) :
    orderedWeight f O d U A = ordered (Forecast.capped f d (O ∪ U) A) O := by
  funext i
  have h : earlierSet (O \ A) i = earlierSet O i \ A := by
    ext x
    simp only [earlierSet,Finset.mem_sdiff,Finset.mem_filter]
    tauto
  unfold orderedWeight ordered
  rw [h]
  by_cases hi : i ∈ O
  · rw [ite_eq_left hi,ignore_pinned f d _ A (insert i (earlierSet O i)),ignore_pinned f d _ A (earlierSet O i)]
    by_cases ha : i ∈ A
    · have he : insert i (earlierSet O i) \ A = earlierSet O i \ A := by
        ext j
        simp only [Finset.mem_sdiff,Finset.mem_insert]
        grind
      rw [he,sub_self,ite_eq_right (by simp [ha])]
    rw [Finset.insert_sdiff_of_notMem _ ha,ite_eq_left (Finset.mem_sdiff.mpr ⟨hi,ha⟩)]
  simp [hi]

theorem ordered_release {f : Objective n} (hf : Submodular f) (hd : ∀ i, 0 ≤ d i)
    (U A : Items n) (c i : Fin n) :
    orderedWeight f O d (insert c U) A i ≤ orderedWeight f O d U A i := by
  unfold orderedWeight ordered
  rw [Finset.union_insert]
  split
  · exact marginal_release hf hd _ _ _ _ _
  exact le_rfl

theorem after_pin (U A : Items n) (c : Fin n) :
    orderedWeight f O d (insert c U) (insert c A) = orderedWeight f O d U (insert c A) := by
  have he : Forecast.capped f d (O ∪ insert c U) (insert c A) =
      Forecast.capped f d (O ∪ U) (insert c A) := by
    ext J
    simp [Forecast.capped,Finset.union_insert]
  rw [orderedWeight,orderedWeight,he]

variable {f d}

theorem ordered_pin (hf : Submodular f) (hd : ∀ i, 0 ≤ d i)
    (U A : Items n) (c i : Fin n) :
    orderedWeight f O d U (insert c A) i ≤ orderedWeight f O d (insert c U) A i := by
  rw [← after_pin,ordered_fixed,ordered_fixed,ordered,ordered]
  split
  next h =>
    have he := pin_antitone hf hd (O ∪ insert c U) A c (Finset.subset_insert i (earlierSet O i))
    unfold pin at he
    linarith only [he]
  exact le_rfl

theorem ordered_pin_total (hf : Submodular f) (hd : ∀ i, 0 ≤ d i)
    (U A : Items n) (c : Fin n) :
    ∑ i, (orderedWeight f O d (insert c U) A i - orderedWeight f O d U (insert c A) i) ≤
      gain f A c := by
  rw [Finset.sum_sub_distrib,← after_pin,ordered_fixed,ordered_fixed,ordered_sum,ordered_sum]
  have hp := pin_nonneg f d A O
    (Finset.mem_union_right O (Finset.mem_insert_self c U))
  have hl := pin_le hf hd (O ∪ insert c U) A ∅ c
  unfold pin at hp hl
  linarith only [hp,hl]

theorem ordered_others (hf : Submodular f) (hd : ∀ i, 0 ≤ d i)
    (U A W : Items n) (c : Fin n) (hc : c ∉ W) :
    ∑ i ∈ W, (orderedWeight f O d (insert c U) A i - orderedWeight f O d U (insert c A) i) ≤
      gain f A c - orderedWeight f O d (insert c U) A c := by
  let g := fun i => orderedWeight f O d (insert c U) A i - orderedWeight f O d U (insert c A) i
  have h := (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ (insert c W))
    (f:=g) (fun i _ _ => sub_nonneg.mpr (ordered_pin O hf hd U A c i))).trans
      (ordered_pin_total O hf hd U A c)
  have he : g c = orderedWeight f O d (insert c U) A c := by
    have hz : orderedWeight f O d U (insert c A) c = 0 := by simp [orderedWeight,ordered]
    simp only [g,hz,sub_zero]
  rw [Finset.sum_insert hc,he,add_comm] at h
  exact le_sub_iff_add_le.mpr h

end
end Secretary.General.Forecast.Rings
