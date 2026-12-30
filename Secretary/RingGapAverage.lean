import Secretary.RingBirthProjection

/-! Average over an early row before testing the surviving labels of
the late race. The two parts use independent rows. -/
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

open Residual (birthLaw)
open Master.History (unit_draws batch batch_meas)
variable (S : Items n) (q : State n) (b : RaceRow n) (s : ℝ)

def frozenRow (u : RaceRow n) :=
  if s < freeze then batch b (choices M f S q) s freeze u else b

def rowTest (X : RaceRow n → ℝ) (V : Items n) :=
  ∫ u, X (retainBirths V (frozenRow M f S q b s u)) ∂birthLaw n

def gapAverage (e : Fin n) (t : ℝ) (X : RaceRow n → ℝ) :=
  if t < freeze then earlyAverage M f S q b s t (readBirths S X)
  else lateAverage M f q e (rowTest M f S q b s X) (List.finRange n)
    (General.visible S b freeze) (max s freeze) t

variable {s} {B : ℝ} {X : RaceRow n → ℝ}

theorem visible_before (h : s ≤ freeze) (hb : ∀ i ∈ S, b i ≤ s) :
    General.visible S b freeze = S := by
  apply Finset.filter_true_of_mem
  exact fun i hi => by simpa only [horizon,min_self] using (hb i hi).trans h

theorem row_visible (hs : start ≤ s) (hb : s < freeze → ∀ i ∈ S, b i ≤ s) :
    ∀ᵐ u ∂birthLaw n, General.visible S (frozenRow M f S q b s u) freeze =
      General.visible S b freeze := by
  filter_upwards [unit_draws n] with u hu
  rw [frozenRow]
  split
  next h => rw [visible_batch_at S b s hs h.le le_rfl (hb h) hu,visible_before S b h.le (hb h)]
  next => rfl

theorem rowTest_int (s : ℝ) (hm : Measurable X) (hB : ∀ c, ‖X c‖ ≤ B) (V : Items n) :
    Integrable (fun u => X (retainBirths V (frozenRow M f S q b s u))) (birthLaw n) := by
  have hc : Measurable (frozenRow M f S q b s) := by
    unfold frozenRow
    by_cases h : s < freeze
    · simp only [h,ite_true]
      exact batch_meas _ measurable_const measurable_const measurable_const measurable_id
    · simp only [h,ite_false]; exact measurable_const
  exact Master.bounded (hm.comp ((retain_meas V).comp hc)) (fun _ => hB _)

theorem rowTest_field (hs : start ≤ s) (hb : s < freeze → ∀ i ∈ S, b i ≤ s)
    (hm : Measurable X) (hB : ∀ c, ‖X c‖ ≤ B) {V : Items n}
    (hv : V ⊆ General.visible S b freeze) {t : ℝ} (ht : freeze < t) :
    rowTest M f S q b s (refreshDrift M f S q (readBirths S X) t) V =
      raceField M f q (rowTest M f S q b s X) V := by
  let F := fun u U => X (retainBirths U (frozenRow M f S q b s u))
  have h₁ (U) : Integrable (fun u => F u U) (birthLaw n) := rowTest_int M f S q b s hm hB _
  have he : rowTest M f S q b s (refreshDrift M f S q (readBirths S X) t) V =
      ∫ u, raceField M f q (F u) V ∂birthLaw n := by
    apply integral_congr_ae
    filter_upwards [row_visible M f S q b hs hb] with u hu
    exact refreshDrift_late M f S _ q X (hu.symm ▸ hv) ht
  rw [he,raceField]
  simp only [raceField,integral_div]
  rw [integral_finsetSum _ (fun i _ => show Integrable (fun u => F u (V.erase i) - F u V)
    (birthLaw n) from (h₁ (V.erase i)).sub (h₁ V))]
  simp only [fun i => integral_sub (h₁ (V.erase i)) (h₁ V)]
  rfl

theorem gap_late_field (e : Fin n) (hs : start ≤ s) (hb : s < freeze → ∀ i ∈ S, b i ≤ s)
    (hm : Measurable X) (hB : ∀ c, ‖X c‖ ≤ B) {t : ℝ} (ht : freeze < t) :
    gapAverage M f S q b s e t (refreshDrift M f S q (readBirths S X) t) =
      lateAverage M f q e (raceField M f q (rowTest M f S q b s X))
        (List.finRange n) (General.visible S b freeze) (max s freeze) t := by
  rw [gapAverage,ite_eq_right ht.not_gt]
  unfold lateAverage
  congr 1
  funext x y
  exact rowTest_field M f S q b hs hb hm hB (raceLoop_subset ..) ht

theorem rowTest_freeze (hs : start ≤ s) (h : s < freeze) (hb : ∀ i ∈ S, b i ≤ s)
    (X : RaceRow n → ℝ) :
    rowTest M f S q b s X (General.visible S b freeze) =
      earlyAverage M f S q b s freeze (readBirths S X) := by
  apply integral_congr_ae
  filter_upwards [row_visible M f S q b hs (fun _ => hb)] with u hu
  rw [frozenRow,ite_eq_left h] at hu ⊢
  rw [readBirths,projectBirths,hu]

theorem rowTest_after (h : freeze ≤ s) (X : RaceRow n → ℝ) :
    rowTest M f S q b s X (General.visible S b freeze) = readBirths S X b := by
  simp [rowTest,readBirths,frozenRow,h.not_gt,projectBirths]

theorem gap_early (e : Fin n) (hs : start ≤ s) (h : s < freeze)
    (hb : ∀ i ∈ S, b i ≤ s) {t : ℝ} (ht : t ≤ freeze) (X : RaceRow n → ℝ) :
    gapAverage M f S q b s e t X =
      earlyAverage M f S q b s t (readBirths S X) := by
  rcases ht.eq_or_lt with rfl | ht
  · rw [gapAverage,ite_eq_right (lt_irrefl _),max_eq_right h.le,
      lateAverage_eq M f q e _ (List.nodup_finRange n) _ le_rfl,
      sub_self,raceMean_start,rowTest_freeze M f S q b hs h hb X]
  exact ite_eq_left ht

end
end Secretary.General.Forecast.Rings
