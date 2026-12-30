import Secretary.StopProjection

/-! Eliminate dummies at the level of every fixed schedule.
This allows the arrival policy to work on the original ground set. -/
open Finset SubmodularSecretary MeasureTheory
namespace Secretary.RankStop
noncomputable section
open Profiles
variable {n k : ℕ}

open Calendar (visible)
open Residual (birthLaw)

variable (f : Objective n)

theorem liveValue_pad (P : ℝ → Items (n+k)) (l : List Stop) (A : Items (n+k)) :
    liveValue (pad k f) P l A =
      liveValue f (fun t => Profiles.realPart k (P t)) l (Profiles.realPart k A) := by
  induction l generalizing A with
  | nil => rfl
  | cons e l ih =>
    rw [liveValue,liveValue,live_pad,sum_image (Fin.castAdd_injective n k).injOn,ih]
    simp only [ih,real_insert]

def realBirth (k : ℕ) (b : Fin (n+k) → ℝ) : Fin n → ℝ := fun i => b (Fin.castAdd k i)

theorem realBirth_law (n k : ℕ) :
    MeasurePreserving (realBirth k) (birthLaw (n+k)) (birthLaw n) := by
  let S : Items (n+k) := (univ : Items n).image (Fin.castAdd k)
  let g : Fin n → S := fun i => ⟨Fin.castAdd k i,mem_image_of_mem _ (mem_univ i)⟩
  have hg : Function.Bijective g := by
    constructor
    · intro i j h
      exact Fin.castAdd_injective n k (congrArg Subtype.val h)
    · rintro ⟨y,hy⟩
      obtain ⟨i,_,rfl⟩ := mem_image.mp hy
      exact ⟨i,rfl⟩
  exact restrictBirth_law S (Equiv.ofBijective g hg)

theorem value_pad (hf : Submodular f) (b : Fin (n+k) → ℝ) (l : List Stop) :
    value (pad k f) (visible b) l (initial (n+k)) true =
      value f (visible (realBirth k b)) l (initial n) true := by
  have he : (fun t => Profiles.realPart k (visible b t)) = visible (realBirth k b) := by
    ext t i
    unfold Profiles.realPart visible
    rw [mem_filter,mem_filter,mem_filter]
    simp [realBirth]
  rw [initial_live _ _ (pad_submodular k f hf),initial_live _ _ hf,liveValue_pad,he]
  simp [Profiles.realPart]

theorem scheduleValue_pad (hf : Submodular f) (k : ℕ) (l : List Stop) :
    scheduleValue (pad k f) l = scheduleValue f l := by
  have hm := realBirth_law n k
  rw [scheduleValue,scheduleValue,← hm.map_eq,integral_map
    (f := fun b => value f (visible b) l (initial n) true) hm.measurable.aemeasurable
    (value_meas f measurable_const measurable_id _ _).aestronglyMeasurable]
  exact integral_congr_ae (Filter.Eventually.of_forall fun b => value_pad f hf b l)

theorem ordinary_optimum (h₁ : 25 ≤ k) (h₂ : k < 92)
    (hn : Nonnegative f) (hf : Submodular f) :
    0.32337 * optimum k f ≤
      ∫ w, scheduleValue f (pathAt (ordinaryPlan h₁) 1 w) ∂pathLaw (ordinaryPlan h₁) := by
  obtain ⟨O,hO,_,hv⟩ := padded_optimum k f
  have h := ordinary_calendar h₁ h₂ (f := pad k f) (fun _ => hn _)
    (pad_submodular k f hf) hO
  rw [hv] at h
  simp only [scheduleValue_pad f hf] at h
  rw [show (0.32337:ℝ) = 32337/100000 by norm_num]
  exact h

end
end Secretary.RankStop
