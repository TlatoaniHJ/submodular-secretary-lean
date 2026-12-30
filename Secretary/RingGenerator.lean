import Secretary.RingLawLimit

/-! The online generator on the common history. The arrival rate
counts each missing label once. Refresh rates use the frozen horizon. -/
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

open Master.History (Observes StateTest Path update_meas)
variable (t : ℝ) (X : FullTest n) (S : Items n)

def refreshRate : StateTest n := fun b l =>
  refreshDrift M f S (closeLog f (∅,∅) l) (readBirths S (fun c => X S c l)) t b

def entryDelta (e : Fin n) : StateTest n := fun b l =>
  enter M f S e t (X (insert e S)) b l - X S b l

def arrivalRate : StateTest n := fun b l =>
  ∑ e ∈ Finset.univ \ S, entryDelta M f t X S e b l * (1-t)⁻¹

def generator : FullTest n := fun U b l =>
  refreshRate M f t X U b l + arrivalRate M f t X U b l

variable {X t} {B : ℝ} {Ω : Type} [MeasurableSpace Ω] {u : Ω → ℝ}

theorem refreshRate_family (hu : Measurable u) (h : Reads B X) :
    TestFamily (fun w => refreshRate M f (u w) X S) := by
  intro W _ p b l hp hb hl
  obtain ⟨q,hq⟩ := closeLog_fixed f hl (∅,∅)
  have ht := hu.comp hp
  have hv := frozenVisible_meas S hb ht
  have hx := (h S).1 ((project_meas S).comp hb) hl
  have hs : Measurable (fun w => speed (u (p w))) := (ht.min measurable_const).inv
  simp only [refreshRate,hq,refreshDrift,readBirths]
  apply Arrival.select_real _ hv (fun V w => ∑ i ∈ choices M f V q,
    (X S (projectBirths S (Function.update (b w) i (u (p w)))) (l w) -
      X S (projectBirths S (b w)) (l w)) * speed (u (p w)))
  exact fun V => Finset.measurable_sum _ fun i _ =>
    (((h S).1 ((project_meas S).comp (update_meas hb i ht)) hl).sub hx).mul hs

theorem entryDelta_family (e : Fin n) (hu : Measurable u) (h : Reads B X) :
    TestFamily (fun w => entryDelta M f (u w) X S e) := by
  intro W _ p b l hp hb hl
  exact (enter_meas M f S e hb (hu.comp hp) hl (h _)).sub ((h S).1 hb hl)

theorem arrivalRate_family (hu : Measurable u) (h : Reads B X) :
    TestFamily (fun w => arrivalRate M f (u w) X S) := by
  intro W _ p b l hp hb hl
  exact Finset.measurable_sum _ fun i _ =>
    (entryDelta_family M f S i hu h hp hb hl).mul (measurable_const.sub (hu.comp hp)).inv

theorem generator_family (hu : Measurable u) (h : Reads B X) :
    TestFamily (fun w => generator M f (u w) X S) :=
  fun hp hb hl => (refreshRate_family M f S hu h hp hb hl).add
    (arrivalRate_family M f S hu h hp hb hl)

def generatorBound (n : ℕ) (T : ℝ) := n * (2 * start⁻¹ + 4 * (1-T)⁻¹)

theorem finite_sum_bound {g : Fin n → ℝ} {C : ℝ} (hc : 0 ≤ C)
    (hg : ∀ i ∈ S, ‖g i‖ ≤ C) : ‖∑ i ∈ S, g i‖ ≤ n * C := by
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hg).trans ?_)
  rw [Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by simpa using Finset.card_le_univ S)) hc

theorem refreshRate_bound (ht : start ≤ t) (h : Reads B X) (b : RaceRow n)
    (l : Calendar.Log n) : ‖refreshRate M f t X S b l‖ ≤ n * ((B+B) * start⁻¹) := by
  have hb := (norm_nonneg _).trans ((h S).2 b l)
  have hs : start ≤ horizon t := le_min ht start_lt.2.1.le
  have hp := start_lt.1
  have hw : ‖speed t‖ ≤ start⁻¹ := by
    rw [speed,Real.norm_of_nonneg (inv_nonneg.mpr (hp.le.trans hs))]
    exact inv_anti₀ hp hs
  apply finite_sum_bound _ (mul_nonneg (add_nonneg hb hb) (inv_nonneg.mpr hp.le))
  intro i _
  exact norm_mul_le_of_le ((norm_sub_le _ _).trans (add_le_add ((h S).2 _ _) ((h S).2 _ _))) hw

theorem arrivalRate_bound {T : ℝ} (ht : t ≤ T) (hT : T < 1)
    (h : Reads B X) (b : RaceRow n) (l : Calendar.Log n) :
    ‖arrivalRate M f t X S b l‖ ≤ n * (((B+(B+B))+B) * (1-T)⁻¹) := by
  have hb := (norm_nonneg _).trans ((h S).2 b l)
  have hp := sub_pos.mpr hT
  have hw : ‖(1-t)⁻¹‖ ≤ (1-T)⁻¹ := by
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (sub_nonneg.mpr (ht.trans hT.le)))]
    exact inv_anti₀ hp (sub_le_sub_left ht 1)
  apply finite_sum_bound _ (by positivity)
  intro i hi
  have he := (Finset.mem_sdiff.mp hi).2
  exact norm_mul_le_of_le ((norm_sub_le _ _).trans
    (add_le_add ((enter_obs M f he (ht.trans hT.le) (h (insert i S))).2 b l)
      ((h S).2 b l))) hw

theorem generator_reads {T : ℝ} (ht : t ∈ Icc start T) (hT : T < 1) (h : Reads B X) :
    Reads (generatorBound n T * B) (generator M f t X) := by
  intro U
  refine ⟨?_,?_⟩
  · intro W _ b l hb hl
    exact generator_family M f U (show Measurable (fun _ : W => t) from measurable_const) h measurable_id hb hl
  intro b l
  rw [generator]
  refine (norm_add_le _ _).trans ((add_le_add (refreshRate_bound M f U ht.1 h b l)
    (arrivalRate_bound M f U ht.2 hT h b l)).trans_eq ?_)
  unfold generatorBound
  ring

end
end Secretary.General.Forecast.Rings
