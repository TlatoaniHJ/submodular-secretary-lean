import Secretary.MasterForward

/-! Scaling a box of independent uniforms one coordinate at a time. No continuity assumption on the observation is needed. -/
open MeasureTheory Finset
namespace Secretary.Master.History.Cube
open Residual
noncomputable section
variable {n : ℕ} {s t B : ℝ} {F : (Fin n → ℝ) → ℝ}

def gate (S : Finset (Fin n)) (t : ℝ) (F : (Fin n → ℝ) → ℝ) (b : Fin n → ℝ) :=
  if ∀ i ∈ S, b i ≤ t then F b else 0

def stretch (S : Finset (Fin n)) (t : ℝ) (b : Fin n → ℝ) (i : Fin n) :=
  if i ∈ S then t * b i else b i

theorem stretch_meas (S : Finset (Fin n)) {Ω : Type} [MeasurableSpace Ω] {v : Ω → ℝ}
    {c : Ω → Fin n → ℝ} (hv : Measurable v) (hc : Measurable c) :
    Measurable (fun x => stretch S (v x) (c x)) := by
  apply Measurable.of_eval
  intro i
  have hi := (measurable_pi_apply i).comp hc
  by_cases h : i ∈ S
  · simp only [stretch,h,ite_true]
    exact hv.mul hi
  · simp only [stretch,h,ite_false]
    exact hi

theorem gate_int (S : Finset (Fin n)) (t : ℝ) (hi : Integrable F (birthLaw n)) :
    Integrable (gate S t F) (birthLaw n) := by
  have he : gate S t F = {b | ∀ i ∈ S, b i ≤ t}.indicator F := by
    ext b
    unfold gate
    split
    · exact (Set.indicator_of_mem (by assumption : b ∈ {b | ∀ i ∈ S, b i ≤ t}) F).symm
    · exact (Set.indicator_of_notMem (by assumption : b ∉ {b | ∀ i ∈ S, b i ≤ t}) F).symm
  rw [he]
  apply hi.indicator
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
    measurableSet_le (measurable_pi_apply i) measurable_const

theorem scale (S : Finset (Fin n)) (ht : t ∈ Set.Ioc (0:ℝ) 1)
    (hm : Measurable F) (hb : ∀ b, ‖F b‖ ≤ B) :
    (∫ b, gate S t F b ∂birthLaw n) =
      t ^ S.card * ∫ b, F (stretch S t b) ∂birthLaw n := by
  induction S using Finset.induction_on generalizing F with
  | empty =>
    have he : stretch (∅ : Finset (Fin n)) t = id := by ext; simp [stretch]
    simp [he,gate]
  | @insert i S hi ih =>
    have h1 (b : Fin n → ℝ) (u : ℝ) :
        gate (insert i S) t F (Function.update b i u) =
          if u ≤ t then gate S t (fun c => F (Function.update c i u)) b else 0 := by
      have he : (∀ j ∈ S, Function.update b i u j ≤ t) ↔ (∀ j ∈ S, b j ≤ t) := by
        apply forall_congr'
        intro j
        exact forall_congr' fun hj => by rw [Function.update_of_ne (ne_of_mem_of_not_mem hj hi)]
      simp only [gate,forall_mem_insert,Function.update_self,he,ite_and]
    have h2 (b : Fin n → ℝ) (u : ℝ) :
        stretch (insert i S) t (Function.update b i u) =
          Function.update (stretch S t b) i (t*u) := by
      ext j
      by_cases hj : j = i <;> simp [stretch,hj]
    have hi' : Integrable (fun b => F (stretch (insert i S) t b)) (birthLaw n) :=
      bounded (hm.comp (stretch_meas _ measurable_const measurable_id)) fun _ => hb _
    rw [resample i _ (gate_int _ _ (bounded hm hb)),resample i _ hi',card_insert_of_notMem hi]
    have hh (u : ℝ) :
        (∫ b, gate (insert i S) t F (Function.update b i u) ∂birthLaw n) =
        if u ≤ t then t ^ S.card * ∫ b, F (Function.update (stretch S t b) i u) ∂birthLaw n else 0 := by
      by_cases hu : u ≤ t
      · simp only [h1,hu,ite_true]
        exact ih (hm.comp (update_meas measurable_id i measurable_const)) fun _ => hb _
      · simp [h1,hu]
    let G := fun v => ∫ b, F (Function.update (stretch S t b) i v) ∂birthLaw n
    simp only [hh,h2]
    rw [early t ⟨ht.1.le,ht.2⟩ (fun v => t ^ S.card * G v),intervalIntegral.integral_const_mul,
      ← unit_interval (fun u => G (t*u)),intervalIntegral.integral_comp_mul_left G ht.1.ne',
      mul_zero,mul_one,smul_eq_mul,pow_succ]
    field_simp [ht.1.ne']

end
end Secretary.Master.History.Cube
