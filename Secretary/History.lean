import Secretary.Integrability
import Secretary.Payments
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! The threshold ledger associated to the actual online output. We order the
accepted items by the input permutation and use the times in their stored rows.
Clipping to [p,1] makes the ledger nonnegative even on off-support tapes. -/
open Finset MeasureTheory SubmodularSecretary
namespace Secretary.Payments
open Arrival
noncomputable section
variable {n : ℕ} (f : Objective n) (V : ℝ)

theorem cutoff_bounds : 0 < cutoff ∧ cutoff ≤ 1 := by
  unfold cutoff
  exact ⟨by positivity, (div_le_iff₀ (Real.exp_pos _)).mpr
    (by simp)⟩

def clip (t : ℝ) := min 1 (max cutoff t)

theorem gamma_bounds (t : ℝ) : 0 ≤ gamma (clip t) ∧ gamma (clip t) ≤ 1 := by
  have hp : 0 < clip t := lt_min zero_lt_one (lt_max_of_lt_left cutoff_bounds.1)
  have ht : clip t ≤ 1 := min_le_left _ _
  have h := Real.log_le_sub_one_of_pos (one_div_pos.mpr hp)
  constructor
  · exact mul_nonneg hp.le (Real.log_nonneg ((le_div_iff₀ hp).mpr (by simpa)))
  · apply (mul_le_mul_of_nonneg_left h hp.le).trans
    rw [mul_sub,mul_one_div_cancel hp.ne',mul_one]
    exact sub_le_self _ hp.le

theorem payment_nonneg (hm : MonotoneObjective f) (hs : Submodular f)
    (O : List (Fin n)) (A : Items n) (i : Fin n) (t z : ℝ) :
    0 ≤ payment f V O A i (clip t) z := by
  obtain ⟨h,h'⟩ := gamma_bounds t
  apply add_nonneg
  · exact mul_nonneg (sub_nonneg.mpr h') (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
  · exact mul_nonneg h (sub_nonneg.mpr (owners_antitone f V hm hs O (subset_insert _ _) z))

def stamped (l : List (Fin n)) (t : Fin n → ℝ) :=
  l.map (fun i => (clip (t i),i))

theorem stamped_nonneg (hm : MonotoneObjective f) (hs : Submodular f)
    (O l : List (Fin n)) (t : Fin n → ℝ) (A : Items n) (z : ℝ) :
    0 ≤ ledger f V O (stamped l t) A z := by
  induction l generalizing A with
  | nil => exact le_rfl
  | cons i l ih => exact add_nonneg (payment_nonneg f V hm hs O A i (t i) z) (ih (insert i A))

theorem measurable_layer (a : ℝ) : Measurable (layer a) :=
  measurable_const.indicator measurableSet_Ioc

theorem measurable_owners (O : List (Fin n)) (A : Items n) :
    Measurable (owners f V O A) := by
  induction O generalizing A with
  | nil => exact measurable_const
  | cons i l ih => exact (measurable_layer _).add (ih (insert i A))

theorem measurable_stamped {Ω : Type} [MeasurableSpace Ω] (O l : List (Fin n))
    (t : Ω → Fin n → ℝ) (ht : ∀ i, Measurable (fun u => t u i)) (A : Items n) :
    Measurable (fun p : Ω × ℝ => ledger f V O (stamped l (t p.1)) A p.2) := by
  induction l generalizing A with
  | nil => exact measurable_const
  | cons i l ih =>
    have hc : Measurable (fun p : Ω × ℝ => clip (t p.1 i)) :=
      measurable_const.min (measurable_const.max ((ht i).comp measurable_fst))
    have hg : Measurable (fun p : Ω × ℝ => gamma (clip (t p.1 i))) :=
      hc.mul ((measurable_const.div hc).log)
    exact (((measurable_const.sub hg).mul ((measurable_layer _).comp measurable_snd)).add
      (hg.mul (((measurable_owners f V O A).sub
        (measurable_owners f V O (insert i A))).comp measurable_snd))).add (ih (insert i A))

variable (M : Constraint n) (π : Equiv.Perm (Fin n))

def accepted (u : Tape n) : Items n := ((algorithm n).finish M f u π).accepted
def times (u : Tape n) (i : Fin n) : ℝ :=
  ((((algorithm n).finish M f u π).memory : Memory n).rows i).time

def buyers (A : Items n) := ((List.finRange n).map π).filter (fun i => decide (i ∈ A))

def history (u : Tape n) := stamped (buyers π (accepted f M π u)) (times f M π u)

theorem history_bought (u : Tape n) : bought (history f M π u) = accepted f M π u := by
  ext i
  simp only [bought,history,stamped,List.map_map,Function.comp_def,show (fun i : Fin n => i) = id from rfl, List.map_id,
    buyers,List.mem_toFinset,List.mem_filter,decide_eq_true_eq]
  exact and_iff_right (List.mem_map.mpr ⟨π.symm i,List.mem_finRange _,π.apply_symm_apply _⟩)

theorem measurable_accepted : Measurable (accepted f M π) := by
  have h (A : Items n) : Measurable (fun u : Tape n =>
      if accepted f M π u = A then (1 : ℝ) else 0) :=
    run_measurable M f ((List.finRange n).map π)
      (fun _ _ B => if B = A then 1 else 0) (fun _ _ _ _ => measurable_const)
  apply measurable_to_countable'
  intro A
  simpa [Set.preimage,Set.mem_singleton_iff] using (h A) (measurableSet_singleton (1 : ℝ))

theorem measurable_times (i : Fin n) : Measurable (fun u => times f M π u i) :=
  run_measurable M f ((List.finRange n).map π)
    (fun m _ _ => (m.rows i).time) (fun _ _ _ h => h.time i)

def charge (O : List (Fin n)) (u : Tape n) (z : ℝ) :=
  ledger f (f O.toFinset) O (history f M π u) ∅ z

theorem measurable_charge (O : List (Fin n)) :
    Measurable (Function.uncurry (charge f M π O)) :=
  select_real _ ((measurable_accepted f M π).comp measurable_fst)
    (fun A p => ledger f (f O.toFinset) O (stamped (buyers π A) (times f M π p.1)) ∅ p.2)
    (fun A => measurable_stamped f _ O (buyers π A) _ (measurable_times f M π) ∅)

end
end Secretary.Payments
