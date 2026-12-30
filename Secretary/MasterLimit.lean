import Secretary.MasterValue
import Secretary.ArrivalLimit

/-! Both processes can be compared strictly before the terminal time.
On the clock side every observable of the purchased set is absolutely
continuous on the entire interval, by the signed drift formula. -/
open MeasureTheory SubmodularSecretary Filter Set
open scoped Topology
namespace Secretary.Master
open Arrival Payments Payments.Weight Probe
noncomputable section
variable {n : ℕ} (M : Constraint n) (f g : Objective n)

def observed (s : ℝ) := mean M f (fun A _ _ => g A : Probe n) 0 s

theorem observed_ac (hn : 0 < n) :
    AbsolutelyContinuousOnInterval (observed M f g) cutoff 1 := by
  let H : Value n := fun A _ => g A
  let C := ∫ b, H (Recorder.save (n := n) []) (Calendar.visible b 0) ∂Residual.birthLaw n
  have hi := divided M f (drift M f H) 0
  have hc : ContDiffOn ℝ 1 (fun _ : ℝ => C) (uIcc cutoff 1) := contDiffOn_const
  have he := hc.absolutelyContinuousOnInterval.add
    (hi.absolutelyContinuousOnInterval_intervalIntegral (c := cutoff) (by simp))
  apply he.congr
  rw [uIcc_of_le cutoff_bounds.2]
  intro t ht
  exact (drift_identity M f 0 t H hn ht).symm

theorem observed_limit (hn : 0 < n) :
    Tendsto (observed M f g) (𝓝[<] 1) (𝓝 (observed M f g 1)) := by
  have hp := pb.trans b1
  have h := (observed_ac M f g hn).continuousOn
  rw [uIcc_of_le hp.le] at h
  apply (h 1 ⟨hp.le,le_rfl⟩).tendsto.mono_left
  exact le_inf nhdsWithin_le_nhds (le_principal_iff.mpr (Icc_mem_nhdsLT hp))

def PrefixComparison : Prop :=
  ∀ (m : ℕ), 0 < m → ∀ (B : Constraint m) (g : Objective m),
    Nonnegative g → Submodular g → MonotoneObjective g →
      ∀ t ∈ Ico cutoff 1, observed B g g t ≤ prefixMean B g t

theorem final_of_prefix (h : PrefixComparison) : FinalComparison := by
  intro m hn B g hg hs hm
  apply le_of_tendsto_of_tendsto (observed_limit B g g hn) (expected_limit B g)
  filter_upwards [Ico_mem_nhdsLT (pb.trans b1)] with t ht
  exact h m hn B g hg hs hm t ht

theorem guarantee_of_prefix (h : PrefixComparison) : MonotoneMatroidGuarantee :=
  guarantee_of_final (final_of_prefix h)

end
end Secretary.Master
