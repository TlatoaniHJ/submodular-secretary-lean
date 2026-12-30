import Secretary.Transition

/-! Integrate the proposal and acceptance coordinates of the actual rule,
holding fixed the history and calendar after the refresh step. -/
open Finset MeasureTheory SubmodularSecretary
namespace Secretary.Arrival
open Payments Calendar
noncomputable section

theorem coin_mass (c r : ℝ) (hr : 0 ≤ r) (hu : r ≤ 1) :
    (∫ v in (0:ℝ)..1, if v ≤ r then c else 0) = r * c := by
  let g := fun v : ℝ => if v ≤ r then c else 0
  have hL : Set.EqOn (fun _ => c) g (Set.uIoo 0 r) := by
    rw [Set.uIoo_of_le hr]
    exact fun _ hv => (ite_eq_left hv.2.le).symm
  have hR : Set.EqOn (fun _ => (0:ℝ)) g (Set.uIoo r 1) := by
    rw [Set.uIoo_of_le hu]
    exact fun _ hv => (ite_eq_right hv.1.not_ge).symm
  change (∫ v in (0:ℝ)..1, g v) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_const.congr_uIoo hL) (intervalIntegrable_const.congr_uIoo hR),
    intervalIntegral.integral_congr_uIoo hL.symm,
    intervalIntegral.integral_congr_uIoo hR.symm]
  simp

variable {n : ℕ} (M : Constraint n) {S A : Items n} {e : Fin n}
    {f : Objective n} {m : Memory n} {t : ℝ} {b τ : Fin n → ℝ} {l : Calendar.Log n}

def redraw (m : Memory n) (e : Fin n) (u v : ℝ) : Memory n :=
  {m with tape := Function.update (Function.update m.tape (e,.inr 1) u) (e,.inr 2) v}

def successful (m : Memory n) (S A : Items n) (e : Fin n) (t : ℝ) (b : Fin n → ℝ)
    (f : Objective n) (g : ℝ → ℝ) (u v : ℝ) :=
  if decision M (redraw m e u v) S A e t b f then g (t*u) else 0

open scoped Classical in
theorem coin_integral (ha : A ⊆ S) (hi : M.indep A = true) (hc : Accurate f S A m)
    (hl : bought l = A) (hd : Describes m.rows ∅ l)
    (ht : ∀ p ∈ l, p.1 ≤ t) (ho : l.Pairwise (fun p q => p.1 < q.1))
    (hp : cutoff ≤ t) (hv : visible τ t = S) (he : t < τ e)
    (h : ∀ x ∈ S, b x = τ x) (g : ℝ → ℝ) (u : ℝ) (hu : u ≤ 1) :
    weight M f l t τ * (∫ v in (0:ℝ)..1, successful M m S A e t b f g u v) =
      if currentNominee M S A e f then
        weight M f l t (Function.update τ e (t*u)) * g (t*u)
      else 0 := by
  have he' : e ∉ S := by rw [← hv]; simp [he.not_ge]
  let r := max cutoff (t*u) / max (max cutoff (t*u)) (Calendar.span M τ e t)
  have hdec (v : ℝ) : decision M (redraw m e u v) S A e t b f = true ↔
      currentNominee M S A e f ∧ compatible M f (Function.update τ e (t*u)) ∅ l ∧ v ≤ r := by
    simpa [redraw,proposedTime,r] using
      decision_iff M (m := redraw m e u v) ha hc hl hd ht hv he' h
  by_cases hy : currentNominee M S A e f
  · have hne : e ∉ bought l := by rw [hl]; exact fun hx => he' (ha hx)
    have hs : M.indep {e} = true :=
      M.hereditary (singleton_subset_iff.mpr (mem_insert_self _ _)) (hy.independent ha hi)
    have hb : t*u ≤ t := mul_le_of_le_one_right (cutoff_bounds.1.le.trans hp) hu
    rw [ite_eq_left hy,insertion M τ e t f l (t*u) hp hb he hs hne ho]
    split
    next ok =>
      have h₁ : 0 < max cutoff (t*u) := lt_max_of_lt_left cutoff_bounds.1
      have h₂ : 0 < max (max cutoff (t*u)) (Calendar.span M τ e t) := lt_max_of_lt_left h₁
      have hr : r ≤ 1 := (div_le_one h₂).mpr (le_max_left _ _)
      simp only [successful,hdec,hy,ok,true_and,coin_mass _ r (div_nonneg h₁.le h₂.le) hr]
      exact (mul_assoc _ _ _).symm
    next no => simp [successful,hdec,no]
  · simp [successful,hdec,hy]

open scoped Classical in
/-- For successful arrivals, the accepted birth coordinate has the density
of the augmented calendar times 1/t. The test function can depend on the
birth and all the fixed state. This is an iterated Lebesgue integral over
the two independent unit coordinates of the private tape. -/
theorem proposal_integral (ha : A ⊆ S) (hi : M.indep A = true) (hc : Accurate f S A m)
    (hl : bought l = A) (hd : Describes m.rows ∅ l)
    (ht : ∀ p ∈ l, p.1 ≤ t) (ho : l.Pairwise (fun p q => p.1 < q.1))
    (hp : cutoff ≤ t) (hv : visible τ t = S) (he : t < τ e)
    (h : ∀ x ∈ S, b x = τ x) (g : ℝ → ℝ) :
    weight M f l t τ * (∫ u in (0:ℝ)..1, ∫ v in (0:ℝ)..1,
      successful M m S A e t b f g u v) =
    if currentNominee M S A e f then
      t⁻¹ * ∫ β in (0:ℝ)..t, weight M f l t (Function.update τ e β) * g β
    else 0 := by
  rw [← intervalIntegral.integral_const_mul]
  let G (β : ℝ) := weight M f l t (Function.update τ e β) * g β
  have HH : (∫ u in (0:ℝ)..1, weight M f l t τ *
      ∫ v in (0:ℝ)..1, successful M m S A e t b f g u v) =
      ∫ u in (0:ℝ)..1, if currentNominee M S A e f then G (t*u) else 0 := by
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le zero_le_one]
    intro u hu
    exact coin_integral M ha hi hc hl hd ht ho hp hv he h g u hu.2
  rw [HH]
  split
  next =>
    simp only [intervalIntegral.integral_comp_mul_left G
      (cutoff_bounds.1.trans_le hp).ne',mul_zero,mul_one,smul_eq_mul]
    rfl
  next => simp

theorem proposal_integrable (ho : l.Pairwise (fun p q => p.1 < q.1))
    (hpos : ∀ p ∈ l, 0 < p.1) (hu : e ∉ bought l) (hp : cutoff ≤ t)
    (g : ℝ → ℝ) (hg : ContinuousOn g (Set.uIcc 0 t)) :
    IntervalIntegrable (fun β => weight M f l t (Function.update τ e β) * g β)
      volume 0 t := by
  have hm : Monotone (fun β => weight M f l t (Function.update τ e β)) := by
    intro x y hxy
    apply weight_later M f hp hpos ho
    · intro i
      by_cases hi : i = e
      · simpa [hi] using hxy
      · simp [hi]
    · intro i hi
      simp [show i ≠ e from fun h => hu (h ▸ hi)]
  exact hm.intervalIntegrable.mul_continuousOn hg

end
end Secretary.Arrival
