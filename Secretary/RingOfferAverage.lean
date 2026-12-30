import Secretary.RingPinnedOffer

/-! Resampling one birth coordinate converts its offer hazard into
the unconditional arrival jump and the mean purchase correction. -/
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
open Master.History (update_meas isolate resample)
variable {t B : ℝ} {X : FullTest n}

theorem buyMean_int (e : Fin n) (ht : t ≤ 1) (h : Reads B X) :
    Integrable (buyMean M f e t X) (birthLaw n) :=
  Master.bounded (buyMean_meas M f measurable_id measurable_const (fun _ => ht) h e)
    (fun _ => buyMean_bound M f _ t h e)

theorem proposal_average (e : Fin n) (ht : t ≤ 1) (h : Reads B X) :
    Integrable (fun b => proposalValue M f b X t e) (birthLaw n) ∧
    (∫ b, proposalValue M f b X t e ∂birthLaw n) =
      ∫ b, buyMean M f e t X b ∂birthLaw n := by
  have hi : Integrable (fun p : RaceRow n × ℝ =>
      buyMean M f e t X (Function.update p.1 e p.2)) ((birthLaw n).prod unitBirth) :=
    Master.bounded (buyMean_meas M f (update_meas measurable_fst e measurable_snd)
      measurable_const (fun _ => ht) h e) (fun _ => buyMean_bound M f _ t h e)
  refine ⟨hi.integral_prod_left,?_⟩
  rw [resample e _ (buyMean_int M f e ht h)]
  exact integral_integral_swap hi

theorem mean_pinned_offer (e : Fin n) (ht : t ∈ Ioo start 1) (h : Reads B X) :
    replayLaw M f t (offerRate M f t X e) =
      (∫ b, pinnedJump M f b X t e ∂birthLaw n) +
        speed t * ∫ b, buyMean M f e t X b ∂birthLaw n := by
  obtain ⟨hi,he⟩ := proposal_average M f e ht.2.le h
  have hj : Integrable (fun b => pinnedJump M f b X t e) (birthLaw n) :=
    Master.bounded (pinnedJump_meas M f e measurable_id measurable_const (fun _ => ht.2.le) h)
      (fun _ => pinnedJump_bound M f e _ t h)
  rw [replayLaw_pinned M f t (offerRate_reads M f ht.2.le h e)]
  simp only [fun b => pinned_offer_rate M f b e ht h]
  rw [isolate e (fun b => pinnedJump M f b X t e + speed t * proposalValue M f b X t e)
    (hj.add (hi.const_mul (speed t)))
    (fun b u => by simp only [proposalValue,pinnedJump,Function.update_idem])
    (s:=t) ⟨start_lt.1.le.trans ht.1.le,ht.2⟩,integral_add hj (hi.const_mul _),
    integral_const_mul,he]

end
end Secretary.General.Forecast.Rings
