import Secretary.StopBirthSum

/-! Interleave arrivals and accepted clock points. The identity
holds for any test of the list of stops and current prefix. -/
open Finset SubmodularSecretary MeasureTheory
namespace Secretary.RankStop
noncomputable section
open Profiles
variable {n k : ℕ}
open Calendar (visible)
open Residual (birthLaw unitBirth)



variable (p : Plan k) (b : Fin n → ℝ) (F : List Stop → Items n → ℝ)

def labelDelta (w : Events ℝ) (i : Fin n) :=
  birthDelta b (F (upto p w (b i))) i

def pointDelta (w : Events ℝ) (e : ℝ × ℝ) :=
  F (visit p (picks p w) e) (visible b e.1) - F (picks p w) (visible b e.1)

theorem labels_append (hb : Function.Injective b) (w : Events ℝ) (e : ℝ × ℝ)
    (hw : ∀ y ∈ w, y.1 < e.1) (he : ∀ i, b i ≠ e.1) :
    (∑ i, labelDelta p b F (w ++ [e]) i) - (∑ i, labelDelta p b F w i) =
      F (picks p (w ++ [e])) univ - F (picks p w) univ - pointDelta p b F w e := by
  have hi (i : Fin n) :
      labelDelta p b F (w ++ [e]) i - labelDelta p b F w i =
        if i ∈ (visible b e.1)ᶜ then
          birthDelta b (F (picks p (w ++ [e]))) i - birthDelta b (F (picks p w)) i
        else 0 := by
    unfold labelDelta
    by_cases h : i ∈ visible b e.1
    · have ht := lt_of_le_of_ne ((Calendar.mem_visible _ _ _).mp h) (he i)
      simp [upto_append p w e ht,h]
    · have ht := le_of_not_ge (mt (Calendar.mem_visible _ _ _).mpr h)
      have h₁ : ∀ y ∈ w, y.1 ≤ b i := fun y hy => (hw y hy).le.trans ht
      have h₂ : ∀ y ∈ w ++ [e], y.1 ≤ b i := by
        simp only [List.forall_mem_append,List.forall_mem_singleton]
        exact ⟨h₁,ht⟩
      simp [upto_eq p w h₁,upto_eq p _ h₂,h]
  rw [← sum_sub_distrib]
  simp only [hi,← sum_filter,filter_mem_eq_inter,univ_inter,sum_sub_distrib,
    visible_tail b _ hb,pointDelta,picks_append]
  ring

theorem mixed_balance (hb : Function.Injective b) (w : Events ℝ)
    (hw : w.Pairwise (fun e d => e.1 < d.1)) (ht : ∀ e ∈ w, ∀ i, b i ≠ e.1) :
    F (picks p w) univ - F [] ∅ =
      (∑ i, labelDelta p b F w i) + feesInOrder (pointDelta p b F) w := by
  induction w using List.reverseRecOn with
  | nil =>
    have h := visible_sum b (F []) hb univ (fun _ _ => subset_univ _)
    exact h.symm.trans (add_zero _).symm
  | append_singleton w e ih =>
    obtain ⟨hs,_,he⟩ := List.pairwise_append.mp hw
    have hd : ∀ y ∈ w, y.1 < e.1 := fun y hy => he y hy e (by simp)
    specialize ih hs (fun y hy => ht y (by simp [hy]))
    have hi := labels_append p b F hb w e hd (ht e (by simp))
    rw [fees_append _ _ _ hd]
    linarith only [hi,ih]

end
end Secretary.RankStop
