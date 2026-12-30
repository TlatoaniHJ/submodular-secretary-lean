import Secretary.OnlineTrack

/-! Repack the uniform clock vector and independent draw rows as the private tape of the counted rule. -/
open MeasureTheory ProbabilityTheory Finset SubmodularSecretary
namespace Secretary.Master.History.Online
open Calendar Payments Coupling Residual Arrival
noncomputable section
variable {n : ℕ} (M : Constraint n) (f : Objective n)

open scoped Classical
abbrev Inputs (n : ℕ) := (Fin n → ℝ) × Rows n

def pack (p : Inputs n) : Tape n := fun k =>
  Sum.elim (p.2 k.1).1 (fun j => if j = 0 then p.1 k.1 else
    if j = 1 then (p.2 k.1).2.1 else (p.2 k.1).2.2) k.2

theorem pack_meas (n : ℕ) : Measurable (pack (n := n)) := by
  apply Measurable.of_eval
  rintro ⟨i,j|j⟩
  · exact (measurable_pi_apply j).comp (((measurable_pi_apply i).comp measurable_snd).fst)
  · fin_cases j
    · exact (measurable_pi_apply i).comp measurable_fst
    · exact ((measurable_pi_apply i).comp measurable_snd).snd.fst
    · exact ((measurable_pi_apply i).comp measurable_snd).snd.snd

theorem pack_law (n : ℕ) : MeasurePreserving pack ((birthLaw n).prod (rowLaw n)) (Arrival.law n) := by
  refine ⟨pack_meas n,Eq.symm ?_⟩
  change Measure.pi (fun _ : Fin n × (Fin n ⊕ Fin 3) => unitBirth) = _
  apply Measure.pi_eq
  intro S hS
  let C := fun i => S (i,.inr 0)
  let D := fun i => (Set.univ.pi (fun j => S (i,.inl j))) ×ˢ
    (S (i,.inr 1) ×ˢ S (i,.inr 2))
  have he : pack ⁻¹' (Set.univ.pi S) = Set.univ.pi C ×ˢ Set.univ.pi D := by
    ext p
    simp only [Set.mem_pi,Set.mem_univ,forall_const,Set.mem_prod,C,D]
    constructor
    · intro H
      have h k := H k (Set.mem_univ _)
      exact ⟨fun i => h (i,.inr 0),fun i => ⟨fun j => h (i,.inl j),h (i,.inr 1),h (i,.inr 2)⟩⟩
    · rintro ⟨h,h'⟩ ⟨i,j|j⟩ _
      · exact (h' i).1 j
      · fin_cases j
        · exact h i
        · exact (h' i).2.1
        · exact (h' i).2.2
  rw [Measure.map_apply (pack_meas n) (MeasurableSet.univ_pi hS),he,
    Measure.prod_prod,birthLaw,rowLaw,Measure.pi_pi,Measure.pi_pi,← Finset.prod_mul_distrib,
    Fintype.prod_prod_type]
  refine prod_congr rfl fun i _ => ?_
  simp only [C,D,drawLaw,birthLaw,Measure.prod_prod,Measure.pi_pi,Fintype.prod_sum_type,
    Fin.prod_univ_succ,Fin.prod_univ_zero,mul_one]
  rw [show ((0 : Fin 1).succ).succ = (2 : Fin 3) by rfl,
    show (0 : Fin 2).succ = (1 : Fin 3) by rfl]
  exact mul_left_comm _ _ _

end
end Secretary.Master.History.Online
