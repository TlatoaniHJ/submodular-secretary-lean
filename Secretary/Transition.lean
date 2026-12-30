import Secretary.Replay

/-! The online decision at an arrival after refreshing. On histories
with positive weight, the decision is precisely a likelihood-ratio test. -/
open Finset SubmodularSecretary
namespace Secretary.Arrival
open Payments Calendar
noncomputable section
variable {n : ℕ} (M : Constraint n) {S A : Items n} {e : Fin n}
    {f : Objective n} {m : Memory n} {t : ℝ} {b τ : Fin n → ℝ} {l : Calendar.Log n}

theorem spanTime_ext (seen : Items n) (xs : List (Fin n)) (h : ∀ x ∈ xs, b x = τ x)
    (B : Items n) :
    (spanTime e b t xs B).run M seen = (spanTime e τ t xs B).run M seen := by
  induction xs generalizing B with
  | nil => rfl
  | cons x xs ih =>
    simp only [spanTime,Test.run,h x (by simp)]
    split <;> split <;> simp [Test.run,ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

theorem sigma_ext (seen : Items n) (h : ∀ x ∈ S, b x = τ x) :
    sigma M seen e b t S = sigma M seen e τ t S := by
  have ho : ordered S (-b) = ordered S (-τ) :=
    ordered_ext fun x hx => congrArg Neg.neg (h x hx)
  unfold sigma
  rw [ho,spanTime_ext M seen _ (τ := τ) (fun x hx => h x ((ordered_mem _ _ x).mp hx))]

def proposedTime (m : Memory n) (e : Fin n) (t : ℝ) := t * m.tape (e, .inr 1)

def decision (m : Memory n) (S A : Items n) (e : Fin n) (t : ℝ) (b : Fin n → ℝ)
    (f : Objective n) :=
  ((afterRefresh m (insert e S) A e t (answers f m (insert e S) A e) b).run M
    (insert e S)).1.2

def currentNominee (S A : Items n) (e : Fin n) (f : Objective n) : Prop :=
  e ∈ ((nominees A (insert e S) (fun x => f (insert x A))).run M univ).1

theorem currentNominee.independent {N : Constraint n} (h : currentNominee N S A e f)
    (ha : A ⊆ S) (hi : N.indep A = true) :
    N.indep (insert e A) = true := by
  have hb := nominee_basis N univ A (insert e S) (fun x => f (insert x A))
    (ha.trans (subset_insert _ _)) (subset_univ _) hi
  exact N.hereditary (insert_subset (mem_union_right _ h) subset_union_left) hb.2.1.2.1

theorem decision_iff (ha : A ⊆ S) (hc : Accurate f S A m)
    (hl : bought l = A) (hd : Describes m.rows ∅ l)
    (ht : ∀ p ∈ l, p.1 ≤ t) (hv : visible τ t = S) (he : e ∉ S)
    (h : ∀ x ∈ S, b x = τ x) :
    let β := proposedTime m e t
    decision M m S A e t b f = true ↔
      currentNominee M S A e f ∧ compatible M f (Function.update τ e β) ∅ l ∧
      m.tape (e, .inr 2) ≤ max cutoff β / max (max cutoff β) (Calendar.span M τ e t) := by
  let β := proposedTime m e t
  have hup : ∀ x ∈ insert e S, Function.update b e β x = Function.update τ e β x := by
    intro x hx
    by_cases hx' : x = e
    · simp [hx']
    · simp [hx',h x ((mem_insert.mp hx).resolve_left hx')]
  have hsub : ∀ p ∈ l, visible (Function.update τ e β) p.1 ⊆ insert e S := by
    intro p hp x hx
    by_cases hx' : x = e
    · simp [hx']
    apply mem_insert_of_mem
    rw [← hv,mem_visible]
    rw [mem_visible,Function.update_of_ne hx'] at hx
    exact hx.trans (ht p hp)
  have hc' := check_compatible M _ _ ha hc hl hd hup hsub
  have hs := sigma_ext M (t := t) (e := e) (insert e S) h
  have heq : Calendar.span M τ e t = sigma M (insert e S) e b t S := by
    rw [Calendar.span,hv,hs]
  have hn := nominees_ext M (ha.trans (subset_insert e S)) Subset.rfl
    (u := answers f m (insert e S) A e) (v := fun x => f (insert x A))
    (current f (ha.trans (subset_insert _ _)))
  dsimp only
  rw [heq]
  simp only [decision,afterRefresh,Test.run_bind,hn,currentNominee]
  split
  next hy =>
    rw [Test.run_bind]
    dsimp only
    unfold β proposedTime at hc'
    split
    next ok =>
      rw [Test.run_bind]
      dsimp only
      have success := hc'.mp ok
      simp only [hy,true_and,erase_insert he,sigma,proposedTime,success]
      split
      next y => simp [Test.run,record,y]
      next n => simp [Test.run,record,n]
    next no =>
      have hno := mt hc'.mpr no
      simp [Test.run,record,proposedTime,hno]
  next hno => simp [hno,Test.run,record]

end
end Secretary.Arrival
