import Secretary.Distinguished

/-! Sum the conditional payment from each ring, evaluated on its
strict past. Sorting and deleting a coordinate remove the dependence
on the original enumeration of the master clock. -/
open MeasureTheory
namespace Secretary.Master
open Residual
noncomputable section
variable (K : ℝ → List ℝ → ℝ) (s : ℝ)

def paid (l : List ℝ) (t : ℝ) := if t ≤ s then K t (past l t) else 0

theorem sum_paid (P : List ℝ → ℝ) (h0 : P [] = 0)
    (h : ∀ l : List ℝ, l.Pairwise (· ≤ ·) → ∀ t, (∀ a ∈ l, a ≤ t) →
      P (l ++ [t]) = P l + K t l)
    (l : List ℝ) (ho : l.Pairwise (· < ·)) :
    (l.map (paid K s l)).sum = P (rings l s) := by
  induction l using List.reverseRecOn with
  | nil => exact h0.symm
  | append_singleton l t ih =>
    obtain ⟨hl,_,hc⟩ := List.pairwise_append.mp ho
    have hlt : ∀ a ∈ l, a < t := fun a ha => hc a ha t (by simp)
    have he : l.map (paid K s (l ++ [t])) = l.map (paid K s l) := by
      apply List.map_congr_left
      intro a ha
      simp [paid,past,not_lt.mpr (hlt a ha).le]
    have hp : past (l ++ [t]) t = l := by
      simp only [past,List.filter_append]
      have hl' : l.filter (fun b => decide (b < t)) = l :=
        List.filter_eq_self.mpr (fun b hb => decide_eq_true (hlt b hb))
      simp [hl']
    rw [List.map_append,he,List.sum_append,ih hl]
    by_cases ht : t ≤ s
    · have he' : rings l s = l := List.filter_eq_self.mpr fun a ha =>
        decide_eq_true ((hlt a ha).le.trans ht)
      have h1 : rings (l ++ [t]) s = l ++ [t] := by
        simp only [rings,List.filter_append]
        unfold rings at he'
        simp [he',ht]
      rw [he',h1,h l (hl.imp fun a => le_of_lt a) t (fun a ha => (hlt a ha).le)]
      simp [paid,ht,hp]
    · simp [paid,ht,rings]

def paymentTest (m : ℕ) : Test m := fun p =>
  if time p.1 ≤ s then K (time p.1) (rings (schedule p.2) (time p.1)) else 0

theorem sum_identity (P : List ℝ → ℝ) (h0 : P [] = 0)
    (h : ∀ l : List ℝ, l.Pairwise (· ≤ ·) → ∀ t, (∀ a ∈ l, a ≤ t) →
      P (l ++ [t]) = P l + K t l) (m : ℕ) :
    ∀ᵐ u ∂birthLaw m, pointSum (paymentTest K s) m u = P (rings (schedule u) s) := by
  filter_upwards [no_ties m] with u hu
  have ho : (schedule u).Pairwise (· < ·) :=
    (List.pairwise_and_iff.mpr ⟨sorted u,show (schedule u).Pairwise (· ≠ ·)
      from nodup_schedule hu⟩).imp fun h => lt_of_le_of_ne h.1 h.2
  rw [← sum_paid K s P h0 h (schedule u) ho, sum_schedule]
  cases m with
  | zero => simp [pointSum]
  | succ m =>
    simp only [pointSum,paid,paymentTest,past_delete hu]

end
end Secretary.Master
