import Secretary.Increment

/-! Exact finite-time comparison with the same list of past rings.
Only births can occur in the comparison interval. -/
open MeasureTheory Finset SubmodularSecretary
namespace Secretary.Residual
open Payments Coupling Calendar
open scoped Classical
noncomputable section
variable {n : ℕ} (M : Constraint n) (f : Objective n) (X : Items n) (V z : ℝ)
variable (l : List ℝ) (ht : l.Pairwise (· ≤ ·)) {s t : ℝ}
variable (hl : ∀ v ∈ l, v ≤ s) (hst : s ≤ t)

def arrived (s t : ℝ) (l : List ℝ) (x : Fin n) (u : Marks n l) (b : Fin n → ℝ) :=
  if b x ≤ t then indicator M f X V z s l x u b else 0

include ht hl hst in
theorem interval_gain (u : Marks n l) (b : Fin n → ℝ) :
    total M f X V z b t l u - total M f X V z b s l u ≤
      ∑ x, (arrived M f X V z s t l x u b - arrived M f X V z s s l x u b) := by
  let L := run M f (visible b) l ∅ u
  let B := visible b t \ visible b s
  have hi : M.indep (bought L) = true := by
    simpa only [empty_union,L] using feasible M f (visible b) l ∅ ht (visible_mono _)
      (fun _ _ => empty_subset _) M.empty u
  have hb := batch M X f V z (visible b s) B
    (disjoint_left.mpr fun _ ha hb => (mem_sdiff.mp hb).2 ha) L hi
  have he : visible b s ∪ B = visible b t :=
    union_sdiff_of_subset (visible_mono b hst)
  rw [he] at hb
  have heq : (∑ x ∈ B, if exposed M (insert x (visible b s)) X f V z L x then (1:ℝ) else 0)
      = ∑ x, (arrived M f X V z s t l x u b - arrived M f X V z s s l x u b) := by
    rw [← sum_subset (subset_univ B) (f := fun x =>
      arrived M f X V z s t l x u b - arrived M f X V z s s l x u b) (by
        intro x _ hx
        by_cases h : b x ≤ s
        · simp [arrived,h,h.trans hst]
        have hn : ¬ b x ≤ t := fun ht' => hx (by simp [B,h,ht'])
        simp [arrived,h,hn])]
    apply sum_congr rfl
    intro x hx
    simp only [B,mem_sdiff,mem_visible] at hx
    have hlog : run M f (eraseAt x (visible b)) l ∅ u = L := by
      apply run_eq
      intro a ha
      exact erase_eq_of_notMem (fun h => hx.2 (((mem_visible b a x).mp h).trans (hl a ha)))
    have hp : pivotal M f X V z b s l x u ↔ exposed M (insert x (visible b s)) X f V z L x := by
      rw [pivotal,hlog]
    simp [arrived,indicator,hp,hx.1,hx.2]
  rw [heq] at hb
  dsimp only [total]
  dsimp only [L] at hb
  linarith

theorem arrived_integrable (s t : ℝ) (x : Fin n) (u : Marks n l) :
    Integrable (arrived M f X V z s t l x u) (birthLaw n) :=
  (indicator_integrable M f X V z s l x u).indicator
    (measurableSet_le (measurable_pi_apply x) measurable_const)

theorem arrived_mean (s t : ℝ) (hu : t ∈ Set.Icc (0:ℝ) 1) (x : Fin n) (u : Marks n l) :
    (∫ b, arrived M f X V z s t l x u b ∂birthLaw n) =
    t * ∫ b, indicator M f X V z s l x u b ∂birthLaw n := by
  apply separate x _ t hu
  intro b r
  simp only [indicator,pivotal_update]

include ht hl hst in
theorem window (hs : 0 ≤ s) (hu : t ≤ 1) :
    potential M f X V z t l - potential M f X V z s l ≤
      (t-s) * pressure M f X V z s l := by
  have h (u : Marks n l) :
      (∫ b, total M f X V z b t l u ∂birthLaw n) -
      (∫ b, total M f X V z b s l u ∂birthLaw n) ≤
      (t-s) * ∑ x, ∫ b, indicator M f X V z s l x u b ∂birthLaw n := by
    have h1 := fun x => arrived_integrable M f X V z l s t x u
    have h2 := fun x => arrived_integrable M f X V z l s s x u
    have hi := fun x => (h1 x).sub (h2 x)
    have he := integral_mono ((total_integrable M f X V z t l u).sub
      (total_integrable M f X V z s l u)) (integrable_finsetSum univ (fun x _ => hi x))
        (interval_gain M f X V z l ht hl hst u)
    rw [integral_finsetSum _ (fun x _ => hi x)] at he
    simp only [Pi.sub_apply] at he
    rw [integral_sub (total_integrable M f X V z t l u) (total_integrable M f X V z s l u)] at he
    refine he.trans_eq ?_
    rw [mul_sum]
    apply sum_congr rfl
    intro x _
    rw [integral_sub (h1 x) (h2 x),arrived_mean _ _ _ _ _ _ _ _ ⟨hs.trans hst,hu⟩,
      arrived_mean _ _ _ _ _ _ _ _ ⟨hs,hst.trans hu⟩,sub_mul]
  unfold potential pressure
  rw [← sub_div,← mul_div_assoc,← sum_sub_distrib,sum_comm (s := univ (α := Fin n)),mul_sum]
  exact div_le_div_of_nonneg_right (sum_le_sum fun u _ => h u) (Nat.cast_nonneg _)

include ht hl hst in
theorem between_rings (hm : MonotoneObjective f) (hf : Submodular f)
    (hs : 0 < s) (hu : t ≤ 1) :
    potential M f X V z t l / t ≤ potential M f X V z s l / s := by
  have h := window M f X V z l ht hl hst hs.le hu
  have h' := flow M f X V z s l hm hf ht ⟨hs.le,hst.trans hu⟩
  rw [div_le_div_iff₀ (hs.trans_le hst) hs]
  linarith [mul_le_mul_of_nonneg_left h hs.le,
    mul_le_mul_of_nonneg_left h' (sub_nonneg.mpr hst)]

end
end Secretary.Residual
