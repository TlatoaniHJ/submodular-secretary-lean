import Secretary.StopLiveValue

/-! Projection onto real labels preserves the positive nominees,
including their tie order. Dummy labels never have positive gain. -/
open Finset SubmodularSecretary MeasureTheory
namespace Secretary.RankStop
noncomputable section
open Profiles
variable {n k : ℕ}


variable (f : Objective n) (A P : Items (n+k))

theorem real_insert (i : Fin n) :
    Profiles.realPart k (insert (Fin.castAdd k i) A) = insert i (Profiles.realPart k A) := by
  ext j
  simp [Profiles.realPart,(Fin.castAdd_injective n k).eq_iff]

theorem dummy_insert (i : Fin k) :
    Profiles.realPart k (insert (Fin.natAdd n i) A) = Profiles.realPart k A := by
  ext j
  have h : Fin.castAdd k j ≠ Fin.natAdd n i := by
    intro he
    have he' : j.val = n + i.val := congrArg Fin.val he
    omega
  simp [Profiles.realPart,h]

theorem profit_real (i : Fin n) :
    profit (pad k f) A (Fin.castAdd k i) = profit f (Profiles.realPart k A) i := by
  simp [profit,pad,real_insert]

theorem profit_dummy (i : Fin k) :
    profit (pad k f) A (Fin.natAdd n i) = 0 := by
  simp [profit,pad,dummy_insert]

theorem cast_mem_image (S : Items n) (i : Fin n) :
    Fin.castAdd k i ∈ S.image (Fin.castAdd k) ↔ i ∈ S := by
  simp [(Fin.castAdd_injective n k).eq_iff]

theorem dummy_not_image (S : Items n) (i : Fin k) :
    Fin.natAdd n i ∉ S.image (Fin.castAdd k) := by
  intro h
  obtain ⟨j,_,he⟩ := mem_image.mp h
  have he' : j.val = n + i.val := congrArg Fin.val he
  omega

theorem livePool_pad :
    livePool (pad k f) A P =
      (livePool f (Profiles.realPart k A) (Profiles.realPart k P)).image (Fin.castAdd k) := by
  ext x
  cases x using Fin.addCases with
  | left i =>
    rw [cast_mem_image,livePool,livePool,mem_filter,mem_filter,profit_real]
    simp [Profiles.realPart]
  | right i => exact iff_of_false (by simp [livePool,profit_dummy]) (dummy_not_image _ _)

open scoped Classical

theorem ahead_pad (S : Items n) (i : Fin n) :
    ahead (profit (pad k f) A) (S.image (Fin.castAdd k)) (Fin.castAdd k i) =
      (ahead (profit f (Profiles.realPart k A)) S i).image (Fin.castAdd k) := by
  ext x
  cases x using Fin.addCases with
  | left j =>
    rw [cast_mem_image,ahead,ahead,mem_filter,mem_filter,cast_mem_image]
    have h : Fin.castAdd k i ≤ Fin.castAdd k j ↔ i ≤ j := Iff.rfl
    simp only [Arrival.before,profit_real,h]
  | right j =>
    exact iff_of_false (fun h => dummy_not_image _ _ (mem_filter.mp h).1)
      (dummy_not_image _ _)

theorem live_pad (ℓ : ℕ) :
    live (pad k f) A P ℓ =
      (live f (Profiles.realPart k A) (Profiles.realPart k P) ℓ).image (Fin.castAdd k) := by
  unfold live
  rw [livePool_pad]
  ext x
  cases x using Fin.addCases with
  | left i =>
    rw [cast_mem_image,winners_iff,winners_iff,cast_mem_image,ahead_pad,
      card_image_of_injective _ (Fin.castAdd_injective n k)]
  | right j =>
    exact iff_of_false (fun h => dummy_not_image _ _ (winners_subset _ _ _ h))
      (dummy_not_image _ _)

end
end Secretary.RankStop
