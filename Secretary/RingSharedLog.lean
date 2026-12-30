import Secretary.RingPinnedForward

/-! Observations supported on histories that are still consistent
after inserting the new label and have not purchased that label.
These observations form an invariant class for the log drift. -/
open Set MeasureTheory ProbabilityTheory
open scoped NNReal
namespace Secretary.General.Forecast.Rings
open Combination Enclosure.Program
noncomputable section

open SubmodularSecretary
open scoped Classical ENNReal
variable {n : ℕ}
open Finset
variable (M : Constraint n) (f : Objective n)

open Payments (bought)
variable (d : RaceRow n) (e : Fin n) {φ : Calendar.Log n → ℝ}

def SharedLog (φ : Calendar.Log n → ℝ) : Prop :=
  ∀ l, φ l ≠ 0 → consistentLog M f Finset.univ d (∅,∅) l ∧ e ∉ bought l

theorem shared_last (h : SharedLog M f d e φ) {l : Calendar.Log n} {s : ℝ} {i : Fin n}
    (hl : φ (l ++ [(s,i)]) ≠ 0) :
    (consistentLog M f Finset.univ d (∅,∅) l ∧ e ∉ bought l) ∧
    i ∈ ((Arrival.nominees (closeLog f (∅,∅) l).1 (General.visible Finset.univ d s)
      (fun j => f (insert j (closeLog f (∅,∅) l).2))).run M Finset.univ).1 ∧ i ≠ e := by
  obtain ⟨hc,he⟩ := h _ hl
  unfold consistentLog at hc
  rw [atPurchase_snoc] at hc
  simp only [bought,List.map_append,List.map_cons,List.map_nil,List.toFinset_append,
    List.toFinset_cons,List.toFinset_nil,Finset.mem_union,Finset.mem_insert,Finset.notMem_empty,
    or_false,not_or] at he
  exact ⟨⟨hc.1,he.1⟩,hc.2,Ne.symm he.2⟩

theorem shared_drift (h : SharedLog M f d e φ) (s : ℝ) :
    SharedLog M f d e (logDrift M f d φ s) := by
  intro l hn
  by_contra bad
  have hz : φ l = 0 := by by_contra nh; exact bad (h l nh)
  apply hn
  apply Finset.sum_eq_zero
  intro i _
  have hu : φ (l ++ [(s,i)]) = 0 := by
    by_contra nh
    exact bad (shared_last M f d e h nh).1
  simp [logJump,hu,hz]

def logBound (n : ℕ) := n * (start⁻¹ * 2)

theorem logDrift_test {B s : ℝ} (hs : start ≤ s) (h : LogTest B φ) :
    LogTest (logBound n * B) (logDrift M f d φ s) := by
  refine ⟨?_,?_⟩
  · intro W _ l hl
    exact Finset.measurable_sum _ fun i _ =>
      measurable_const.mul (logJump_meas M f d i h measurable_const hl)
  intro l
  have hp := (norm_nonneg _).trans (h.2 [])
  have hw : ‖speed s‖ ≤ start⁻¹ := by
    rw [Real.norm_of_nonneg (speed_positive hs).le]
    exact inv_anti₀ start_lt.1 (hor_range hs).1
  have ha := start_lt.1
  refine (finite_sum_bound Finset.univ (C:=start⁻¹ * (B+B)) (by positivity)
    (fun i _ => norm_mul_le_of_le hw (logJump_bound M f d s i h l))).trans_eq ?_
  unfold logBound
  ring

end
end Secretary.General.Forecast.Rings
