import SubmodularSecretary.TwoPickPolicy
import Secretary.SamplePositive
import Secretary.Core

/-! Bernoulli marks and an independent arrival permutation restrict
to the same laws on the real labels after adjoining dummies. -/
open Finset SubmodularSecretary
namespace Secretary.RankStop
noncomputable section
variable {n : ℕ} {Ω : Type} [Fintype Ω] {T G : Items n}
open Profiles
variable (m : ℕ)

theorem realPart_map (U : Items n) :
    Profiles.realPart m (U.map (Fin.castAddEmb m)) = U := by
  ext i
  simp only [Profiles.realPart,mem_filter,mem_univ,true_and]
  exact mem_map' _

theorem realPart_section (U : Items (n+m)) :
    (Profiles.realPart m U).map (Fin.castAddEmb m) = (univ : Items n).map (Fin.castAddEmb m) ∩ U := by
  ext i
  simp only [mem_inter,mem_map,Profiles.realPart,mem_filter,mem_univ,true_and,Fin.castAddEmb_apply]
  grind

theorem markMean_map (p : ℝ) (H : Items n → ℝ) :
    markMean p univ (fun U => H (Profiles.realPart m U)) = markMean p univ H := by
  let A := (univ : Items n).map (Fin.castAddEmb m)
  have hs (U : Items (n+m)) : Profiles.realPart m (A ∩ U) = Profiles.realPart m U := by
    rw [show A ∩ U = _ from (realPart_section m U).symm,realPart_map]
  have h := markMean_restrict p A (fun U => H (Profiles.realPart m U))
  simp only [hs] at h
  rw [h]
  symm
  apply sum_bij (fun U _ => U.map (Fin.castAddEmb m))
  · intro U _
    exact mem_powerset.mpr (map_subset_map.mpr (subset_univ _))
  · intro U _ V _ hUV
    exact map_injective _ hUV
  · intro U hU
    exact ⟨Profiles.realPart m U,mem_powerset.mpr (subset_univ _),
      (realPart_section m U).trans (inter_eq_right.mpr (mem_powerset.mp hU))⟩
  · intro U _
    simp only [sampleMass,A,card_map,realPart_map]

open GeneralEveryK (realTrace replaceRealOrder_sum replaceRealOrder_trace realArrivalOrder)

theorem uniform_trace (F : List (Fin n) → ℝ) :
    (∑ τ : Equiv.Perm (Fin (n+m)), uniform τ *
      F (realTrace n m ((List.finRange (n+m)).map τ))) =
      ∑ π : Equiv.Perm (Fin n), uniform π * F ((List.finRange n).map π) := by
  have h := replaceRealOrder_sum n m (realArrivalOrder n m)
    (fun τ => F (realTrace n m ((List.finRange (n+m)).map τ)))
  simp only [replaceRealOrder_trace, sum_const,card_univ,nsmul_eq_mul] at h
  have hn : (0:ℝ) < Fintype.card (Equiv.Perm (Fin n)) := by positivity
  have hm : (0:ℝ) < Fintype.card (Equiv.Perm (Fin (n+m))) := by positivity
  simp only [uniform,← mul_sum,one_div]
  field_simp
  linarith

theorem trace_pool (S : Items n) (l : List (Fin (n+m))) :
    l.filter (fun i => decide (i ∈ S.map (Fin.castAddEmb m))) =
      ((realTrace n m l).filter (fun i => decide (i ∈ S))).map (Fin.castAdd m) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    by_cases h : i.val < n
    · obtain ⟨x,rfl⟩ : ∃ x : Fin n, i = Fin.castAdd m x := ⟨⟨i.val,h⟩,rfl⟩
      rw [GeneralEveryK.realTrace_real_cons]
      have he : Fin.castAdd m x ∈ S.map (Fin.castAddEmb m) ↔ x ∈ S := mem_map' _
      simp only [List.filter_cons,he,decide_eq_true_eq,ih]
      split <;> rfl
    · rw [GeneralEveryK.realTrace_virtual_cons _ _ _ (le_of_not_gt h)]
      have he : i ∉ S.map (Fin.castAddEmb m) := by
        rintro hi
        obtain ⟨x,_,rfl⟩ := mem_map.mp hi
        exact h x.isLt
      simp only [List.filter_cons,he,decide_eq_true_eq,ite_false,ih]


end
end Secretary.RankStop
