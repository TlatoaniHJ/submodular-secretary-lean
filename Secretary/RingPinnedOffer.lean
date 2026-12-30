import Secretary.RingPinnedAverage

/-! At a missing label the offer decomposes into the unmodified
birth jump and the integrated buy-minus-move correction. -/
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

open Residual (birthLaw unitBirth)
variable {b : RaceRow n} {t B : ℝ} {e : Fin n} {X : FullTest n}

def proposalValue (b : RaceRow n) (X : FullTest n) (t : ℝ) (e : Fin n) :=
  ∫ β, buyMean M f e t X (Function.update b e β) ∂unitBirth

theorem pinnedMean_add {φ ψ : Calendar.Log n → ℝ} {C : ℝ}
    (b : RaceRow n) (t : ℝ) (h : LogTest B φ) (k : LogTest C ψ) :
    pinnedMean M f b (fun l => φ l + ψ l) t =
      pinnedMean M f b φ t + pinnedMean M f b ψ t :=
  integral_add (pinned_int M f b t h) (pinned_int M f b t k)

theorem pinned_offer (ht : t ∈ Ioo start 1) (he : t < b e) (h : Reads B X) :
    pinnedView M f b t (offer M f e t X) =
      pinnedView M f (Function.update b e t) t X + speed t * proposalValue M f b X t e := by
  let S := arrived b t
  let Y := X (insert e S)
  let φ := fun l => purchaseStep M f S e t Y (projectBirths S b) l
  have hn : e ∉ S := fun hi => he.not_ge (arrived_iff.mp hi)
  have hh := purchaseStep_obs M f hn ht.2.le (h (insert e S))
  have hk : LogTest (B+B) φ := ⟨fun hl => hh.1 measurable_const hl,fun _ => hh.2 _ _⟩
  have heq : readAt b t (offer M f e t X) =
      fun l => readAt (Function.update b e t) t X l + φ l := by
    funext l
    simp only [readAt,offer,show e ∉ arrived b t from hn,ite_false,enter,atEntry,
      arrived_update (β:=t) le_rfl,project_insert,φ,Y,S]
  have hc : pinnedMean M f b φ t = speed t * proposalValue M f b X t e := by
    simp only [φ,purchaseStep,ite_eq_left ht.1,arrivalChange_project]
    exact pinned_correction M f ⟨ht.1.le,ht.2.le⟩ he h
  rw [pinnedView,pinnedView,heq,pinnedMean_add M f b t (readAt_test _ _ h) hk,hc,
    pinnedMean_congr M f (past_update he.le le_rfl)]

theorem pinned_offer_rate (b : RaceRow n) (e : Fin n) (ht : t ∈ Ioo start 1) (h : Reads B X) :
    pinnedView M f b t (offerRate M f t X e) =
      if t < b e then
        (pinnedJump M f b X t e + speed t * proposalValue M f b X t e) / (1-t)
      else 0 := by
  have heq : pinnedView M f b t (offerRate M f t X e) =
      (1-t)⁻¹ * (pinnedView M f b t (offer M f e t X) - pinnedView M f b t X) := by
    unfold pinnedView pinnedMean
    rw [← integral_sub (pinned_int M f b t (readAt_test _ _ (offer_reads M f e ht.2.le h)))
      (pinned_int M f b t (readAt_test _ _ h)),← integral_const_mul]
    rfl
  rw [heq]
  split
  next he =>
    rw [pinned_offer M f ht he h,pinnedJump,pinnedView_hidden M f he ht.2,div_eq_mul_inv]
    ring
  next he =>
    have hi : e ∈ arrived b t := arrived_iff.mpr (le_of_not_gt he)
    have hh : readAt b t (offer M f e t X) = readAt b t X := by
      funext l
      rw [readAt,offer,ite_eq_left hi,readAt]
    rw [pinnedView,pinnedView,hh,sub_self,mul_zero]

end
end Secretary.General.Forecast.Rings
