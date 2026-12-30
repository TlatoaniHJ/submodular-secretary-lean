import Secretary.ClockRegular
import Secretary.AddPoint

/-! Almost surely every master ring is distinct. Deleting a distinguished
coordinate gives the same past as looking strictly before that ring. -/
open MeasureTheory Finset
namespace Secretary.Master
open Residual
noncomputable section
variable {m : ℕ}

theorem no_ties (m : ℕ) : ∀ᵐ u ∂birthLaw m, Function.Injective u := by
  cases m with
  | zero => exact Filter.Eventually.of_forall fun _ => Function.injective_of_subsingleton _
  | succ m =>
    have : NullSingletonClass unitBirth := by unfold unitBirth; infer_instance
    have h (i : Fin (m+1)) (j : Fin m) :
        ∀ᵐ u ∂birthLaw (m+1), u i ≠ u (i.succAbove j) := by
      have hp := (Measure.measurePreserving_swap (μ := unitBirth) (ν := birthLaw m)).comp
        (measurePreserving_piFinSuccAbove (fun _ : Fin (m+1) => unitBirth) i)
      have hne : ∀ᵐ p ∂(birthLaw m).prod unitBirth, p.2 ≠ p.1 j := by
        apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun measurable_snd
          ((measurable_pi_apply j).comp measurable_fst)).compl).mpr
        exact Filter.Eventually.of_forall fun u => unitBirth.ae_ne (u j)
      exact hp.quasiMeasurePreserving.ae hne
    filter_upwards [ae_all_iff.mpr (fun i => ae_all_iff.mpr (h i))] with u hu
    intro i k he
    by_contra hk
    obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq (Ne.symm hk)
    exact hu i j he

theorem time_inj : Function.Injective time := by
  intro x y h
  exact sub_left_inj.mp (Real.exp_injective h)

theorem order_perm (u : Fin m → ℝ) : (order u).Perm (List.finRange m) :=
  List.mergeSort_perm _ _

theorem mem_schedule (u : Fin m → ℝ) (a : ℝ) :
    a ∈ schedule u ↔ ∃ i, time (u i) = a := by
  simp [schedule,(order_perm u).mem_iff]

theorem nodup_schedule {u : Fin m → ℝ} (hu : Function.Injective u) :
    (schedule u).Nodup :=
  List.Nodup.map (time_inj.comp hu) ((order_perm u).nodup_iff.mpr (List.nodup_finRange m))

def past (l : List ℝ) (a : ℝ) := l.filter fun b => decide (b < a)

theorem past_delete {u : Fin (m+1) → ℝ} (hu : Function.Injective u) (i : Fin (m+1)) :
    past (schedule u) (time (u i)) =
      rings (schedule (i.removeNth u)) (time (u i)) := by
  have hv : Function.Injective (i.removeNth u) := hu.comp Fin.succAbove_right_injective
  apply List.Perm.eq_of_pairwise' ((sorted u).sublist List.filter_sublist)
    ((sorted (i.removeNth u)).sublist List.filter_sublist)
  apply (List.perm_ext_iff_of_nodup ((nodup_schedule hu).filter _)
    ((nodup_schedule hv).filter _)).mpr
  intro a
  simp only [List.mem_filter,mem_schedule,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨j,rfl⟩,h⟩
    have hne : j ≠ i := fun he => h.ne (by rw [he])
    obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq hne
    exact ⟨⟨j,rfl⟩,h.le⟩
  · rintro ⟨⟨j,rfl⟩,h⟩
    exact ⟨⟨i.succAbove j,rfl⟩,lt_of_le_of_ne h fun he =>
      i.succAbove_ne j (hu (time_inj he))⟩

theorem sum_schedule (u : Fin m → ℝ) (g : ℝ → ℝ) :
    ((schedule u).map g).sum = ∑ i, g (time (u i)) := by
  simp only [schedule,List.map_map]
  rw [((order_perm u).map _).sum_eq,← List.sum_toFinset _ (List.nodup_finRange m)]
  simp

end
end Secretary.Master
