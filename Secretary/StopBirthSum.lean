import Secretary.StopCancellation

/-! Telescoping over the distinct births of a fixed set of labels. -/
open Finset SubmodularSecretary MeasureTheory
namespace Secretary.RankStop
noncomputable section
open Profiles
variable {n k : ℕ}
open Calendar (visible)
open Residual (birthLaw unitBirth)



variable (b : Fin n → ℝ) (F : Items n → ℝ)

def birthDelta (x : Fin n) := F (visible b (b x)) - F ((visible b (b x)).erase x)

theorem visible_sum (hb : Function.Injective b) (S : Items n)
    (hs : ∀ x ∈ S, visible b (b x) ⊆ S) :
    ∑ x ∈ S, birthDelta b F x = F S - F ∅ := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hn : S.Nonempty
    · obtain ⟨x,hx,hmax⟩ := exists_max_image S b hn
      have he : visible b (b x) = S :=
        Subset.antisymm (hs x hx) (fun y hy => (Calendar.mem_visible _ _ _).mpr (hmax _ hy))
      have hr : ∀ y ∈ S.erase x, visible b (b y) ⊆ S.erase x := by
        intro y hy i hi
        obtain ⟨hn,hy'⟩ := mem_erase.mp hy
        refine mem_erase.mpr ⟨?_,hs y hy' hi⟩
        rintro rfl
        exact hn (hb (le_antisymm (hmax _ hy') ((Calendar.mem_visible _ _ _).mp hi)))
      rw [← add_sum_erase _ _ hx,ih _ (erase_ssubset hx) hr,birthDelta,he]
      ring
    · simp [not_nonempty_iff_eq_empty.mp hn]

theorem visible_tail (hb : Function.Injective b) (t : ℝ) :
    ∑ i ∈ (visible b t)ᶜ, birthDelta b F i = F univ - F (visible b t) := by
  have h := visible_sum b F hb (visible b t)
    (fun i hi => Calendar.visible_mono b ((Calendar.mem_visible _ _ _).mp hi))
  have hu := visible_sum b F hb univ (fun _ _ => subset_univ _)
  rw [← sum_add_sum_compl (visible b t),h] at hu
  linarith

end
end Secretary.RankStop
