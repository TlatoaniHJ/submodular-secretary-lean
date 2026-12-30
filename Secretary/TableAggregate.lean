import Secretary.TableCut
import Secretary.TableArrival

/-! Upper bound for the sampled graph. Each source can be accepted
adaptively, with the table already visible. -/
open Finset SubmodularSecretary
namespace Secretary.Partition.Table
noncomputable section
variable {n m : ℕ} {Ω ι : Type} [Fintype ι] [DecidableEq ι] {γ : ι → Type}
  [∀ i, Fintype (γ i)] (P : ∀ i, Prior (γ i)) (e : ι → Fin n)
  (b : ∀ i, γ i → Fin n) (U : ι → ℝ) (W : ∀ i, γ i → ℝ)
  (A : TimedPolicy Ω n) (s : Ω) (t : Fin n → ℝ)

def selected (x : Draw γ m) (i : ι) :=
  if e i ∈ timedOutput A n (graph e b U W x) s t then U i else 0

theorem graph_online (ht : Function.Injective t) {M ε : ℝ}
    (hu : ∀ i, 0 ≤ U i) (hw : ∀ i a, 0 ≤ W i a ∧ W i a ≤ M)
    (hm : 0 < m) (he : 0 < ε) (hs : M^2 / m ≤ ε^2) :
    (Prior.tables P m).mean (fun x =>
      graph e b U W x (timedOutput A n (graph e b U W x) s t)) ≤
    (Prior.tables P m).mean (fun x => ∑ i, selected e b U W A s t x i *
      (P i).mean (surviving i (e i) (graph e b U W) (b i) (W i) A s t x))
      + (∑ i, U i) * ε := by
  let F := fun x : Draw γ m => graph e b U W x
  have h (x : Draw γ m) : F x (timedOutput A n (F x) s t) =
      ∑ i, selected e b U W A s t x i * Prior.empirical
        (retained i F (b i) (W i) A s t x) (x i) := by
    simp only [F,selected,graph,ite_mul,zero_mul]
    rfl
  change (Prior.tables P m).mean (fun x => F x (timedOutput A n (F x) s t)) ≤ _
  simp only [h,Prior.exchange,sum_mul,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  apply revenue_bound P i (e i) F (b i) (W i) A s t (graph_local e b U W i)
    ht (hw i) hm he hs _ (hu i)
  intro x
  unfold selected
  split
  · exact ⟨hu _,le_rfl⟩
  · exact ⟨le_rfl,hu _⟩

/-- The benchmark first chooses the maximum in every part, then removes
the rows hit by any incoming table. No retained source loses an edge. -/
theorem graph_offline {M δ : ℝ} (hm : 0 < m) (hu : ∀ i, 0 ≤ U i)
    (hw : ∀ i a, 0 ≤ W i a ∧ W i a ≤ M) (hM : 0 ≤ M)
    (T : Items n) (S : Draw γ m → Items n)
    (hs : ∀ x, S x ⊆ T) (avoid : ∀ x i, U i ≠ 0 → ∀ j, b i (x i j) ∉ S x)
    (lost : ∀ x, (∑ i, if e i ∈ T \ S x then U i else 0) ≤ δ) :
    (∑ i, if e i ∈ T then U i * (P i).mean (W i) else 0) - δ * M ≤
      (Prior.tables P m).mean (fun x => graph e b U W x (S x)) := by
  let full := fun x : Draw γ m => ∑ i, (if e i ∈ T then U i else 0) * Prior.empirical (W i) (x i)
  have he : (Prior.tables P m).mean full = ∑ i, if e i ∈ T then U i * (P i).mean (W i) else 0 := by
    unfold full
    rw [Prior.exchange]
    apply sum_congr rfl
    intro i _
    rw [Prior.scale,Prior.table_average _ _ _ _ hm]
    split <;> simp
  rw [← he,← (Prior.tables P m).const (δ*M),← Prior.sub]
  apply Prior.mono
  intro x
  have hcut (i : ι) (hi : U i ≠ 0) :
      Prior.empirical (fun a => if b i a ∈ S x then 0 else W i a) (x i) =
        Prior.empirical (W i) (x i) := by
    unfold Prior.empirical
    simp only [avoid x i hi,ite_false]
  have hle (i : ι) : Prior.empirical (W i) (x i) ≤ M := by
    have h := sum_le_sum (s := univ) fun j _ => (hw i (x i j)).2
    apply le_trans (mul_le_mul_of_nonneg_left h (inv_nonneg.mpr (Nat.cast_nonneg m)))
    simp [show (m:ℝ) ≠ 0 by positivity]
  rw [sub_le_iff_le_add]
  apply le_trans _ (add_le_add_right (mul_le_mul_of_nonneg_right (lost x) hM) _)
  unfold full graph
  rw [sum_mul,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  by_cases hz : U i = 0
  · simp [hz]
  rw [hcut i hz]
  by_cases h : e i ∈ S x
  · simp [h,hs x h]
  by_cases hy : e i ∈ T
  · simp only [hy,h,mem_sdiff,not_false_eq_true,and_self,ite_true,ite_false,zero_add]
    exact mul_le_mul_of_nonneg_left (hle i) (hu i)
  · simp [h,hy]

end
end Secretary.Partition.Table
