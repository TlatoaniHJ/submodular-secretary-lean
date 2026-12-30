import Secretary.Proposal

/-! Both branches of the one-arrival formula for scalar tests. The
rejected state has no dependence on the private proposal or coin. -/
open Finset MeasureTheory SubmodularSecretary
namespace Secretary.Arrival
open Payments Calendar
noncomputable section

private theorem coin_integrable (r c : ℝ) :
    IntervalIntegrable (fun v : ℝ => if v ≤ r then c else 0) volume 0 1 := by
  have hm : Antitone (fun v : ℝ => if v ≤ r then (1:ℝ) else 0) := by
    intro a b hab
    by_cases hb : b ≤ r
    · simp [hb,hab.trans hb]
    · by_cases ha : a ≤ r <;> simp [ha,hb]
  simpa only [ite_mul,one_mul,zero_mul] using
    (hm.intervalIntegrable (μ := volume) (a := 0) (b := 1)).mul_const c

variable {n : ℕ} (M : Constraint n) {S A : Items n} {e : Fin n}
    {f : Objective n} {m : Memory n} {t : ℝ} {b τ : Fin n → ℝ} {l : Calendar.Log n}

def branchPayoff (m : Memory n) (S A : Items n) (e : Fin n) (t : ℝ) (b : Fin n → ℝ)
    (f : Objective n) (g : ℝ → ℝ) (r u v : ℝ) :=
  if decision M (redraw m e u v) S A e t b f then g (t*u) else r

theorem split_branch (ha : A ⊆ S) (hc : Accurate f S A m)
    (hl : bought l = A) (hd : Describes m.rows ∅ l)
    (ht : ∀ p ∈ l, p.1 ≤ t) (hv : visible τ t = S) (he : t < τ e)
    (h : ∀ x ∈ S, b x = τ x) (g : ℝ → ℝ) (r u : ℝ) :
    (∫ v in (0:ℝ)..1, branchPayoff M m S A e t b f g r u v) =
      r + ∫ v in (0:ℝ)..1, successful M m S A e t b f (fun x => g x - r) u v := by
  classical
  have he' : e ∉ S := by rw [← hv]; simp [he.not_ge]
  let q := max cutoff (t*u) / max (max cutoff (t*u)) (Calendar.span M τ e t)
  have hdec (v : ℝ) : decision M (redraw m e u v) S A e t b f = true ↔
      currentNominee M S A e f ∧ compatible M f (Function.update τ e (t*u)) ∅ l ∧ v ≤ q := by
    simpa [redraw,proposedTime,q] using
      decision_iff M (m := redraw m e u v) ha hc hl hd ht hv he' h
  let F := fun v => successful M m S A e t b f (fun x => g x - r) u v
  have hF : IntervalIntegrable F volume 0 1 := by
    by_cases H : currentNominee M S A e f ∧ compatible M f (Function.update τ e (t*u)) ∅ l
    · simp only [F,successful,hdec,H.1,H.2,true_and]
      exact coin_integrable _ _
    · simp only [F,successful,hdec,← and_assoc,H,false_and,ite_false]
      exact intervalIntegrable_const
  have eq : branchPayoff M m S A e t b f g r u = fun v => r + F v := by
    funext v
    simp only [branchPayoff,F,successful]
    split <;> ring
  rw [eq,intervalIntegral.integral_add intervalIntegrable_const hF]
  simp [F]

open scoped Classical in
/-- The value after rejecting by default, plus the accepted-minus-rejected
correction under the augmented calendar. Holds even at zero old density. -/
theorem arrival_kernel (ha : A ⊆ S) (hi : M.indep A = true) (hc : Accurate f S A m)
    (hl : bought l = A) (hd : Describes m.rows ∅ l)
    (ht : ∀ p ∈ l, p.1 ≤ t) (ho : l.Pairwise (fun p q => p.1 < q.1))
    (hpos : ∀ p ∈ l, 0 < p.1)
    (hp : cutoff ≤ t) (hv : visible τ t = S) (he : t < τ e)
    (h : ∀ x ∈ S, b x = τ x) (g : ℝ → ℝ) (hg : ContinuousOn g (Set.uIcc 0 t)) (r : ℝ) :
    weight M f l t τ * (∫ u in (0:ℝ)..1, ∫ v in (0:ℝ)..1,
        branchPayoff M m S A e t b f g r u v) =
    weight M f l t τ * r + if currentNominee M S A e f then
      t⁻¹ * ∫ β in (0:ℝ)..t, weight M f l t (Function.update τ e β) * (g β - r)
    else 0 := by
  have hn : e ∉ bought l := by
    rw [hl]
    exact fun hA => he.not_ge ((mem_visible _ _ _).mp (hv.symm ▸ ha hA))
  let F (β : ℝ) := weight M f l t (Function.update τ e β) * (g β - r)
  let H (u : ℝ) := if currentNominee M S A e f then F (t*u) else 0
  have ht' := (cutoff_bounds.1.trans_le hp).ne'
  have hf : IntervalIntegrable F volume 0 t :=
    proposal_integrable M ho hpos hn hp _ (hg.sub continuousOn_const)
  have hh : IntervalIntegrable H volume 0 1 := by
    by_cases hy : currentNominee M S A e f
    · simpa [H,hy,div_self ht'] using hf.comp_mul_left (c := t)
    · simp [H,hy]
  rw [← intervalIntegral.integral_const_mul]
  have eq : (∫ u in (0:ℝ)..1, weight M f l t τ *
      ∫ v in (0:ℝ)..1, branchPayoff M m S A e t b f g r u v) =
      ∫ u in (0:ℝ)..1, weight M f l t τ * r + H u := by
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le zero_le_one]
    intro u hu
    dsimp only
    rw [split_branch M ha hc hl hd ht hv he h,mul_add,
      coin_integral M ha hi hc hl hd ht ho hp hv he h _ u hu.2]
  rw [eq,intervalIntegral.integral_add intervalIntegrable_const hh,
    intervalIntegral.integral_const,sub_zero,smul_eq_mul,one_mul]
  by_cases hy : currentNominee M S A e f
  · simp only [H,hy,ite_true,intervalIntegral.integral_comp_mul_left F ht',
      mul_zero,mul_one,smul_eq_mul]
    rfl
  · simp [H,hy]

end
end Secretary.Arrival
