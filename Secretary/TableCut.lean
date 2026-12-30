import Secretary.Prior
import Secretary.Partition

/-! Each source table contributes a weighted sum of directed edges.
Changing one table leaves every query omitting its source unchanged. -/
open Finset SubmodularSecretary
namespace Secretary.Partition.Table
noncomputable section
variable {n m : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {γ : ι → Type}
  (e : ι → Fin n) (b : ∀ i, γ i → Fin n) (U : ι → ℝ) (W : ∀ i, γ i → ℝ)

def graph (x : ∀ i, Fin m → γ i) (S : Items n) : ℝ :=
  ∑ i, if e i ∈ S then U i *
    Prior.empirical (fun a => if b i a ∈ S then 0 else W i a) (x i) else 0

theorem graph_local (i : ι) (x : ∀ i, Fin m → γ i) (y : Fin m → γ i)
    (S : Items n) (h : e i ∉ S) :
    graph e b U W (Function.update x i y) S = graph e b U W x S := by
  apply sum_congr rfl
  intro j _
  by_cases hi : j = i
  · simp [hi,h]
  · rw [Function.update_of_ne hi]

omit [DecidableEq ι] in
theorem graph_cut (hu : ∀ i, 0 ≤ U i) (hw : ∀ i a, 0 ≤ W i a) (x : ∀ i, Fin m → γ i) :
    CutSum (graph e b U W x) := by
  let q := fun i y => Prior.empirical (fun a => if b i a = y then W i a else 0) (x i)
  have hq (i : ι) (y : Fin n) : 0 ≤ q i y := by
    apply mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg m))
    apply sum_nonneg
    intro k _
    dsimp only
    split
    · apply hw
    · exact le_rfl
  refine ⟨fun _ => 0,fun z y => ∑ i, if e i = z then U i * q i y else 0,
    fun _ => le_rfl,?_,?_⟩
  · intro z y
    apply sum_nonneg
    intro i _
    split
    · exact mul_nonneg (hu i) (hq i y)
    · exact le_rfl
  intro S
  have he (i : ι) : (∑ y ∈ univ \ S, q i y) =
      Prior.empirical (fun a => if b i a ∈ S then 0 else W i a) (x i) := by
    unfold q Prior.empirical
    rw [← mul_sum,sum_comm]
    congr 1
    refine sum_congr rfl fun j _ => ?_
    rw [sum_ite_eq]
    simp [ite_not]
  simp only [zero_add]
  rw [sum_comm]
  simp only [sum_comm (s := S) (t := univ),sum_ite_eq]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  by_cases h : e i ∈ S
  · simp only [h,ite_true,← mul_sum,he]
  · simp [h]

end
end Secretary.Partition.Table
