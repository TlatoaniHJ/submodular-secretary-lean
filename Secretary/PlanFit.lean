import Secretary.BudgetMiddle

/-! A reusable bound for arbitrary piecewise constant rank plans.
The integer test refers to the same plan as the counted policy. -/
open Finset SubmodularSecretary MeasureTheory
namespace Secretary.RankStop
noncomputable section
open Profiles
variable {n k : ℕ}
open Calendar (visible)
open Residual (birthLaw unitBirth)


variable (p : Plan k)

theorem plan_flow (hk : 0 < k) {Q : ℕ} (hQ : 0 < Q) :
    OrdinaryFlow Q p.den p.first p.row (rowMean (pathLaw p) (pathAt p) k) := by
  refine ⟨(rowMean_start _ _ k hQ (Filter.Eventually.of_forall (pathAt_start p))).symm.le,?_⟩
  intro B ha hb
  apply equation_cell _ (p.bound B) hb (p.pos.trans_le ha) _
    (fun t _ => rowMean_nonneg _ _ k t)
  have he (i : Slot k) : meanChange (pathLaw p) (pathAt p) (p.row B) i =
      cellRate (p.row B) (rowMean (pathLaw p) (pathAt p) k) i := by
    ext t
    rw [meanChange,rate_integral (fun j => pathRow_integrable p j t)]
    rfl
  constructor
  · intro i
    rw [← he]
    exact cell_regular p i hk ha hb
  · intro i t ht
    rw [← he]
    exact cell_balance p i hk ha hb t ht

def planTotal (Q : ℕ) (r : ℕ → ℕ) :=
  let v := runTable Q p.den p.first p.row r (p.den - p.first)
  ((List.finRange (k+1)).map (fun j => lookup v (j,lastColumn k))).sum

theorem planTotal_eq (Q : ℕ) (r : ℕ → ℕ) :
    planTotal p Q r = gridSum Q p.den p.first p.row r := by
  unfold planTotal gridSum
  simp only [runTable_eq, ← List.sum_toFinset _ (List.nodup_finRange _),
    List.toFinset_finRange]

theorem plan_ratio (hk : 0 < k) {Q : ℕ} (hQ : 0 < Q) (r : ℕ → ℕ)
    (h : 32337 * Q ≤ planTotal p Q r * 100000)
    {f : Objective n} (hn : Nonnegative f) (hf : Submodular f)
    {O : Items n} (ho : O.card = k) :
    (32337:ℝ)/100000 * f O ≤
      ∫ w, scheduleValue f (pathAt p 1 w) ∂pathLaw p := by
  apply le_trans _ (scheduleMean_lower (pathLaw p) (pathAt p) hk
    (Filter.Eventually.of_forall fun w => (pathAt_valid p 1 w).1)
    (fun i => pathRow_integrable p i 1)
    (Filter.Eventually.of_forall fun w => (pathAt_valid p 1 w).2)
    hn hf (scheduleValue_integrable f (pathAt_meas p measurable_const measurable_id)) ho)
  apply mul_le_mul_of_nonneg_right _ (hn O)
  refine le_trans ?_ (gridSum_lower _ _ _ _ r hQ p.pos p.lt.le (plan_flow p hk hQ))
  rw [← planTotal_eq,units,div_le_div_iff₀ (by norm_num) (by exact_mod_cast hQ)]
  exact_mod_cast h

theorem plan_witness {D : Prop} (hk : 0 < k) (h100 : k < 100)
    {Q : ℕ} (hQ : 0 < Q) (r : ℕ → ℕ)
    (h : 32337 * Q ≤ planTotal p Q r * 100000) :
    Nonempty (Budget.Witness n k D) := by
  apply Budget.fromTree (birthLaw n) (treePolicy p n) (tree_admissible p)
  · simp only [Budget.limit,h100,ite_true]
    exact tree_calls p
  · intro _ f hn hf
    rw [tree_calendar p f hk hf]
    obtain ⟨O,hO,_,hv⟩ := padded_optimum k f
    have hh := plan_ratio p hk hQ r h (f := pad k f) (fun _ => hn _)
      (pad_submodular k f hf) hO
    rw [hv] at hh
    simp only [scheduleValue_pad f hf] at hh
    rw [show (0.32337:ℝ) = 32337/100000 by norm_num]
    exact hh


end
end Secretary.RankStop
