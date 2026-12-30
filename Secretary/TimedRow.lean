import Model
import SubmodularSecretary.FanConstruction
import Mathlib.Data.Fin.Tuple.Sort
import Secretary.RowPlan

/-! Freezing the random seed, all arrival times and the other rows induces a fractional plan whenever only the arrived weights of this part can affect prefix queries. -/
open Finset SubmodularSecretary SubmodularSecretary.MonotoneSettled
namespace Secretary.Partition.Row
noncomputable section
variable {n : ℕ}

variable {k : ℕ} {Ω : Type} (c : Parts n) (item : Fin k ↪ Fin n)
  (F : (Fin k → ℝ) → Objective n)

/-- A change in a row weight can affect a query only if the query contains its label. -/
def Local : Prop :=
  ∀ (u v : Fin k → ℝ) (S : Items n), (∀ i, item i ∈ S → u i = v i) → F u S = F v S

theorem timed_plan (hc : ∀ i j, c (item i) = c (item j)) (hf : Local item F)
    (P : TimedPolicy Ω n) (hp : Legal c P) (seed : Ω) (t : Fin n → ℝ)
    (ht : Function.Injective t) :
    ∃ (π : Equiv.Perm (Fin k)) (X : Plan k), X ∈ plans k ∧
      ∀ w i, entry X w i π = if item i ∈ timedOutput P n (F w) seed t then 1 else 0 := by
  let π := Tuple.sort (t ∘ item)
  have hm : StrictMono ((t ∘ item) ∘ π) :=
    (Tuple.monotone_sort (t ∘ item)).strictMono_of_injective
      ((ht.comp item.injective).comp π.injective)
  let A := fun (w : Fin k → ℝ) => timedOutput P n (F (w ∘ π.symm)) seed t
  let X : Plan k := fun w i => if item (π i) ∈ A w then 1 else 0
  refine ⟨π,X,⟨⟨?_,?_⟩,?_,?_⟩,?_⟩
  · intro w i
    change (0:ℝ) ≤ X w i
    unfold X
    split <;> simp
  · intro w i
    change X w i ≤ 1
    unfold X
    split <;> simp
  · intro w
    by_cases h : ∃ i, item (π i) ∈ A w
    · obtain ⟨i,hi⟩ := h
      rw [sum_eq_single i]
      · simp [X,hi]
      · intro j _ hj
        have hn : item (π j) ∉ A w := by
          intro hmem
          have ha : Feasible c (A w) := hp _ seed t
          exact hj (π.injective (item.injective (ha hmem hi (hc _ _))))
        simp [X,hn]
      · simp
    · push Not at h
      simp [X,h]
  · intro w v i he
    let e := item (π i)
    let S := univ.filter (fun j => t j ≤ t e)
    have hg : ∀ U, U ⊆ S → F (w ∘ π.symm) U = F (v ∘ π.symm) U := by
      intro U hU
      apply hf
      intro j hj
      apply he
      apply hm.le_iff_le.mp
      simpa only [Function.comp_apply,Equiv.apply_symm_apply] using (mem_filter.mp (hU hj)).2
    have hm' : e ∈ A w ↔ e ∈ A v := by
      unfold A
      rw [FanGlue.timedOutput_prefix_membership _ _ _ _ _ ht,
        FanGlue.timedOutput_prefix_membership _ _ _ _ _ ht,
        FanGlue.timedRun_local P n _ _ seed t t S (fun _ _ => rfl) hg]
    exact if_congr hm' rfl rfl
  · intro w i
    simp [entry,X,A,Function.comp_def]

end
end Secretary.Partition.Row
