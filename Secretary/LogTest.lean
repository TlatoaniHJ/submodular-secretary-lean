import Secretary.ProbeIdentity
import Secretary.Insertion

/-! Tests of ordered logs that may observe the purchase times. On each
fixed list of labels the test must be measurable in all timestamps. -/
open MeasureTheory Finset SubmodularSecretary
namespace Secretary.Master.History
open Calendar Payments Coupling
noncomputable section
variable {n : ℕ} {Ω : Type} [MeasurableSpace Ω]

inductive Path : (Ω → Log n) → Prop
  | nil : Path (fun _ => [])
  | cons {t : Ω → ℝ} {L : Ω → Log n} (i : Fin n) (ht : Measurable t) (h : Path L) :
      Path (fun w => (t w,i) :: L w)

theorem Path.append {L : Ω → Log n} (h : Path L) {t : Ω → ℝ} (i : Fin n)
    (ht : Measurable t) : Path (fun w => L w ++ [(t w,i)]) := by
  induction h with
  | nil => exact .cons i ht .nil
  | cons j hu _ ih => exact .cons j hu ih

theorem Path.fixed {L : Ω → Log n} (h : Path L) : ∃ A, ∀ w, bought (L w) = A := by
  induction h with
  | nil => exact ⟨∅,fun _ => rfl⟩
  | cons i _ _ ih =>
    obtain ⟨A,hA⟩ := ih
    exact ⟨insert i A, fun w => by simpa [bought] using congrArg (insert i) (hA w)⟩

def Regular (φ : Log n → ℝ) : Prop :=
  ∀ {X : Type} [MeasurableSpace X] {L : X → Log n}, Path L → Measurable (fun w => φ (L w))

def Test (B : ℝ) (φ : Log n → ℝ) : Prop := Regular φ ∧ ∀ L, ‖φ L‖ ≤ B

theorem visible_meas {b : Ω → Fin n → ℝ} {t : Ω → ℝ}
    (hb : Measurable b) (ht : Measurable t) : Measurable (fun w => visible (b w) (t w)) := by
  refine measurable_finset_iff.mpr fun i => ?_
  simp only [mem_visible]
  exact measurableSet_setOfPred.mp (measurableSet_le ((measurable_pi_apply i).comp hb) ht)

variable (M : Constraint n) (f : Objective n) (b : Fin n → ℝ)

theorem hit_meas {b : Ω → Fin n → ℝ} {t : Ω → ℝ}
    (hb : Measurable b) (ht : Measurable t) (A : Items n) (i : Fin n) :
    MeasurableSet {w | i ∈ roster M f A (visible (b w) (t w))} :=
  measurableSet_setOfPred.mpr ((measurable_of_countable
    (fun S => i ∈ roster M f A S)).comp (visible_meas hb ht))

theorem compatible_meas {L : Ω → Log n} (h : Path L) {b : Ω → Fin n → ℝ}
    (hb : Measurable b) (A : Items n) :
    MeasurableSet {w | compatible M f (b w) A (L w)} := by
  induction h generalizing A with
  | nil => simp [compatible]
  | cons i ht _ ih =>
    simp only [compatible,Set.ofPred_and]
    exact (hit_meas M f hb ht A i).inter (ih (insert i A))

def drift (φ : Log n → ℝ) (s : ℝ) (L : Log n) :=
  ∑ i ∈ roster M f (bought L) (visible b s), (φ (L ++ [(s,i)]) - φ L)

variable {φ : Log n → ℝ} {B : ℝ}

theorem drift_meas (h : Regular φ) {L : Ω → Log n} (hl : Path L) {s : Ω → ℝ}
    (hs : Measurable s) : Measurable (fun w => drift M f b φ (s w) (L w)) := by
  obtain ⟨A,hA⟩ := hl.fixed
  simp only [drift,hA]
  apply Arrival.select_real (fun w => visible b (s w)) (visible_meas measurable_const hs)
    (fun S w => ∑ i ∈ roster M f A S, (φ (L w ++ [(s w,i)]) - φ (L w)))
  intro S
  exact Finset.measurable_sum _ fun i _ => (h (hl.append i hs)).sub (h hl)

theorem drift_test (h : Test B φ) (s : ℝ) : Test (n * (B+B)) (drift M f b φ s) := by
  refine ⟨fun hl => drift_meas M f b h.1 hl measurable_const,fun L => ?_⟩
  let S := roster M f (bought L) (visible b s)
  apply (norm_sum_le _ _).trans
  apply (sum_le_sum (s := S) (g := fun _ => B+B) fun i _ =>
    (norm_sub_le (φ (L ++ [(s,i)])) (φ L)).trans (add_le_add (h.2 _) (h.2 _))).trans
  rw [sum_const,nsmul_eq_mul]
  have hb := (norm_nonneg _).trans (h.2 [])
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by simpa using card_le_univ S))
    (add_nonneg hb hb)

end
end Secretary.Master.History
