import Secretary.RowSeparation
import Secretary.RowPlan

/-! Extract a finite mixed test from a strict bound against each fractional plan. The quantifier over plans comes after the support and its coefficients. -/
open Finset SubmodularSecretary SubmodularSecretary.MonotoneSettled
namespace Secretary.Partition.Row
noncomputable section
variable {n : ℕ}

theorem mixed_test {ι : Type} (F : ι → Plan n → ℝ) (hcont : ∀ i, Continuous (F i))
    (hadd : ∀ i X Y a b, F i (a • X + b • Y) = a * F i X + b * F i Y)
    (hzero : ∀ i, F i 0 = 0) {r : ℝ} (hr : 0 < r)
    (h : ∀ X ∈ plans n, ∃ i, F i X < r) :
    ∃ (s : Finset ι) (w : s → ℝ), (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧
      ∀ X ∈ plans n, ∑ i, w i * F i.val X < r := by
  classical
  let U := fun i => {X | F i X < r}
  have ho : ∀ i, IsOpen (U i) := fun i => isOpen_lt (hcont i) continuous_const
  have hall : plans n ⊆ ⋃ i, U i := fun X hx => Set.mem_iUnion.mpr (h X hx)
  obtain ⟨s,hs⟩ := (compact_plans n).elim_finite_subcover U ho hall
  let G := fun X (i : s) => F i.val X
  have hc : Continuous G := continuous_pi fun i => hcont i.val
  have hv : Convex ℝ (G '' plans n) := by
    rintro _ ⟨X,hx,rfl⟩ _ ⟨Y,hy,rfl⟩ a b ha hb hab
    refine ⟨a • X + b • Y,convex_plans n hx hy ha hb hab,?_⟩
    exact funext fun i => hadd _ _ _ _ _
  have hz : 0 ∈ G '' plans n := ⟨0,empty_plan n,funext fun _ => hzero _⟩
  have hm : ∀ x ∈ G '' plans n, ∃ i, x i < r := by
    rintro _ ⟨X,hx,rfl⟩
    obtain ⟨i,hi,hi'⟩ := Set.mem_iUnion₂.mp (hs hx)
    exact ⟨⟨i,hi⟩,hi'⟩
  obtain ⟨w,hw,he,hbound⟩ :=
    finite_separator _ ((compact_plans n).image hc) hv hz hr hm
  exact ⟨s,w,hw,he,fun X hx => hbound _ ⟨X,hx,rfl⟩⟩

end
end Secretary.Partition.Row
