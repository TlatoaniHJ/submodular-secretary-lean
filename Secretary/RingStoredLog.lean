import Secretary.RingTrialIntegral

/-! A chronological purchase log determines both the contracted set
and the set used to evaluate positive marginal gains. Log predicates
are evaluated in the state just before each purchase. -/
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

open Payments

def takeBuyer (q : State n) (i : Fin n) : State n :=
  (insert i q.1, if f q.2 < f (insert i q.2) then insert i q.2 else q.2)

def closeLog (q : State n) (l : Calendar.Log n) :=
  l.foldl (fun x p => takeBuyer f x p.2) q

def atPurchase (P : State n → ℝ → Fin n → Prop) : State n → Calendar.Log n → Prop
  | _, [] => True
  | q, (s,i)::l => P q s i ∧ atPurchase P (takeBuyer f q i) l

variable {P Q : State n → ℝ → Fin n → Prop} {q : State n} {l : Calendar.Log n}

theorem closeLog_buyers (q : State n) (l : Calendar.Log n) :
    (closeLog f q l).1 = q.1 ∪ bought l := by
  induction l generalizing q with
  | nil => simp [closeLog,bought]
  | cons p l ih =>
    change (closeLog f (takeBuyer f q p.2) l).1 = _
    rw [ih]
    simp [takeBuyer,bought,Finset.union_insert,Finset.insert_union]

theorem atPurchase_imp (h : atPurchase f P q l)
    (he : ∀ x s i, i ∈ bought l → P x s i → Q x s i) :
    atPurchase f Q q l := by
  induction l generalizing q with
  | nil => trivial
  | cons p l ih =>
    obtain ⟨s,i⟩ := p
    rw [atPurchase] at h ⊢
    exact ⟨he _ _ i (by simp [bought]) h.1,
      ih h.2 (fun x y j hj => he x y j (by simp [bought] at hj ⊢; exact Or.inr hj))⟩

theorem atPurchase_snoc (s : ℝ) (i : Fin n) :
    atPurchase f P q (l ++ [(s,i)]) ↔ atPurchase f P q l ∧ P (closeLog f q l) s i := by
  induction l generalizing q with
  | nil => simp [atPurchase,closeLog]
  | cons p l ih =>
    obtain ⟨t,j⟩ := p
    rw [List.cons_append,atPurchase,atPurchase,ih,and_assoc]
    rfl

theorem atPurchase_forall {R : Fin n → Prop} :
    atPurchase f (fun _ _ i => R i) q l ↔ ∀ i ∈ bought l, R i := by
  induction l generalizing q with
  | nil => simp [atPurchase,bought]
  | cons p l ih =>
    obtain ⟨t,j⟩ := p
    rw [atPurchase,ih]
    simp [bought]

theorem atPurchase_iff (h : atPurchase f (fun x s i => P x s i ↔ Q x s i) q l) :
    atPurchase f P q l ↔ atPurchase f Q q l := by
  induction l generalizing q with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨y,i⟩ := p
    rw [atPurchase] at h
    rw [atPurchase,atPurchase,h.1,ih h.2]

def rowCorrect (m : Data n) (S : Items n) (x : State n) (s : ℝ) (i : Fin n) : Prop :=
  (m.rows i).time = horizon s ∧ (m.rows i).base = x.1 ∧
    m.scoreBase i = x.2 ∧ x.2 ⊆ x.1 ∧ x.1 ⊆ S ∧
    ∀ j ∈ S \ x.1, (m.rows i).scores j = f (insert j x.2)

structure Stores (m : Data n) (S : Items n) (l : Calendar.Log n) : Prop where
  state : closeLog f (∅,∅) l = (m.purchases,m.positive)
  rows : atPurchase f (rowCorrect f m S) (∅,∅) l

def consistentLog (S : Items n) (b : Fin n → ℝ) (q : State n) (l : Calendar.Log n) :=
  atPurchase f (fun x y i => i ∈
    ((Arrival.nominees x.1 (General.visible S b y) (fun j => f (insert j x.2))).run
      M Finset.univ).1) q l

variable {f} {m : Data n} {S out : Items n} {e : Fin n}

theorem Stores.buyers (h : Stores f m S l) : bought l = m.purchases := by
  simpa only [closeLog_buyers,Finset.empty_union] using congrArg Prod.fst h.state

theorem stores_initial (f : Objective n) (u : Draws n) (a : ℝ) :
    Stores f (General.initial u a) ∅ [] :=
  ⟨rfl,trivial⟩

theorem historical_reply (h : Sound M f m S out) (e : Fin n)
    {x : State n} {y : ℝ} {i : Fin n} (hi : i ∈ m.purchases)
    (hr : rowCorrect (zeroed f) m S x y i) :
    reply f m S out e i = zeroed f (insert e x.2) := by
  have hs := Finset.insert_subset_insert e (hr.2.2.2.1.trans hr.2.2.2.2.1)
  have hv : i ∈ insert e S := Finset.mem_insert_of_mem (h.subset hi)
  simp [reply,General.step,Batch.answers,request,hv,hi,hr.2.2.1,Finset.inter_eq_left.mpr hs,zeroed]

theorem update_scores (h : Sound M f m S out) (e : Fin n)
    {x : State n} {y : ℝ} {i : Fin n} (hi : i ∈ m.purchases)
    (hr : rowCorrect (zeroed f) m S x y i) :
    ∀ j ∈ insert e S \ x.1,
      (updated m e (reply f m S out e) i).scores j = zeroed f (insert j x.2) := by
  intro j hj
  by_cases he : j = e
  · subst j
    simp only [updated,Function.update_self]
    exact historical_reply M h e hi hr
  obtain ⟨hj,hn⟩ := Finset.mem_sdiff.mp hj
  simp only [updated,Function.update_of_ne he]
  exact hr.2.2.2.2.2 j (Finset.mem_sdiff.mpr ⟨(Finset.mem_insert.mp hj).resolve_left he,hn⟩)

theorem checksBirth_iff (h : Sound M f m S out) (hs : Stores (zeroed f) m S l)
    (e : Fin n) (b : Fin n → ℝ) (β : ℝ) :
    checksBirth M f m S out e b β ↔
      consistentLog M (zeroed f) (insert e S) (Function.update b e β) (∅,∅) l := by
  let r := updated m e (reply f m S out e)
  let a := Function.update b e β
  let T := insert e S
  let R := fun i => i ∈ ((Arrival.nominees (r i).base (T.filter (fun j => a j ≤ (r i).time))
    (r i).scores).run M T).1
  let P := fun x : State n => fun y i => i ∈ ((Arrival.nominees x.1 (General.visible T a y)
    (fun j => zeroed f (insert j x.2))).run M Finset.univ).1
  have he : atPurchase (zeroed f) (fun x y i => R i ↔ P x y i) (∅,∅) l := by
    apply atPurchase_imp _ hs.rows
    intro x y i hi hr
    have h₀ : (r i).time = horizon y := hr.1
    have h₁ : (r i).base = x.1 := hr.2.1
    have hv : General.visible T a y ⊆ T := Finset.filter_subset _ _
    have h₂ := Arrival.nominees_ext M (hr.2.2.2.2.1.trans (Finset.subset_insert e S)) hv
      (u:=(r i).scores) (v:=fun j => zeroed f (insert j x.2))
      (fun j hj => update_scores M h e (hs.buyers ▸ hi) hr j
        (Finset.sdiff_subset_sdiff hv Finset.Subset.rfl hj))
    unfold R P
    rw [h₀,h₁]
    exact iff_of_eq (congrArg (fun v => i ∈ v.1) h₂)
  rw [checksBirth,Arrival.rows_iff,← hs.buyers]
  simp only [Finset.mem_toList]
  change (∀ i ∈ bought l, R i) ↔ atPurchase (zeroed f) P (∅,∅) l
  rw [← atPurchase_forall (zeroed f) (q:=(∅,∅))]
  exact atPurchase_iff _ he

end
end Secretary.General.Forecast.Rings
