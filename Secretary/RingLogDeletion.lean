import Secretary.RingSaveLog

/-! Deleting unpurchased labels preserves all earlier nominations.
This gives the converse needed when inserting a birth into a history
of zero weight. -/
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
variable {S T : Items n} {b a : Fin n → ℝ} {q : State n} {l : Calendar.Log n}

def InOrder (l : Calendar.Log n) := l.Pairwise fun x y => x.1 ≤ y.1

theorem visible_mono (S : Items n) (b : Fin n → ℝ) {s t : ℝ} (h : s ≤ t) :
    General.visible S b s ⊆ General.visible S b t :=
  Finset.monotone_filter_right _ (fun _ _ h' => h'.trans (min_le_min_right _ h))

theorem visible_sub (hst : S ⊆ T) (hab : ∀ i ∈ S, a i = b i) (s : ℝ) :
    General.visible S b s ⊆ General.visible T a s := by
  intro i hi
  obtain ⟨hi,hb⟩ := Finset.mem_filter.mp hi
  exact Finset.mem_filter.mpr ⟨hst hi,by rw [hab i hi]; exact hb⟩

theorem consistent_restrict (hst : S ⊆ T) (hab : ∀ i ∈ S, a i = b i)
    (hs : bought l ⊆ S) (ht : InOrder l) (hi : M.indep q.1 = true)
    (hv : ∀ p ∈ l, q.1 ⊆ General.visible S b p.1)
    (hc : consistentLog M f T a q l) :
    consistentLog M f S b q l := by
  induction l generalizing q with
  | nil => trivial
  | cons p l ih =>
    obtain ⟨s,i⟩ := p
    obtain ⟨hs₁,hs₂⟩ : i ∈ S ∧ bought l ⊆ S := by simpa [bought,Finset.insert_subset_iff] using hs
    obtain ⟨ht₁,ht₂⟩ := List.pairwise_cons.mp ht
    have hv₀ := hv (s,i) (by simp)
    have hsub := visible_sub hst hab s
    have h₀ := hv₀.trans hsub
    let v := fun j => f (insert j q.2)
    unfold consistentLog at hc ⊢
    rw [atPurchase] at hc ⊢
    have hh := Arrival.nominee_basis M Finset.univ q.1 (General.visible T a s) v h₀
      (Finset.subset_univ _) hi
    have hy := (Finset.mem_filter.mp (Finset.mem_sdiff.mp (hh.1 hc.1)).1).2
    have hx : i ∈ General.visible S b s :=
      Finset.mem_filter.mpr ⟨hs₁,by rw [← hab i hs₁]; exact hy⟩
    refine ⟨Arrival.nominees_restrict M Finset.univ q.1 v hv₀ hsub (Finset.subset_univ _)
      hi (Finset.mem_inter.mpr ⟨hc.1,hx⟩), ih hs₂ ht₂ ?_ ?_ hc.2⟩
    · exact nominee_indep (Finset.subset_univ _) (Finset.subset_univ _) hi hc.1
    · intro p hp
      exact (Finset.insert_subset hx hv₀).trans (visible_mono S b (ht₁ p hp))

theorem consistent_delete {e : Fin n} (he : e ∉ S) (hs : bought l ⊆ S)
    (ht : InOrder l) {β : ℝ}
    (hc : consistentLog M f (insert e S) (Function.update b e β) (∅,∅) l) :
    consistentLog M f S b (∅,∅) l := by
  apply consistent_restrict M f (Finset.subset_insert _ _) _ hs ht M.empty _ hc
  · intro i hi
    exact Function.update_of_ne (show i ≠ e from fun heq => he (heq ▸ hi)) _ _
  · exact fun _ _ => Finset.empty_subset _

def proposes (S : Items n) (b : Fin n → ℝ) (t : ℝ) (e : Fin n) (l : Calendar.Log n) :=
  e ∈ choices M f (General.visible S b t) (closeLog f (∅,∅) l)

theorem proposes_insert {m : Data n} (hs : Stores (zeroed f) m S l)
    {e : Fin n} (he : e ∉ S) {t β : ℝ} (hb : β ≤ horizon t) :
    proposes M (zeroed f) (insert e S) (Function.update b e β) t e l ↔
      candidate M f m S e t b := by
  simp only [proposes,visible_insert b he,hb,ite_true,hs.state,candidate]

theorem consistent_snoc {e : Fin n} {t : ℝ}
    (hv : (closeLog f (∅,∅) l).1 ⊆ General.visible S b t) :
    consistentLog M f S b (∅,∅) (l ++ [(t,e)]) ↔
      consistentLog M f S b (∅,∅) l ∧ proposes M f S b t e l := by
  have h := Arrival.nominees_ext M hv Finset.Subset.rfl
    (u:=fun i => f (insert i (closeLog f (∅,∅) l).2)) (fun _ _ => rfl)
  unfold consistentLog proposes choices
  rw [atPurchase_snoc,h]

/-- The part of the unnormalized history density that depends on
births. All purchase-time factors remain fixed during insertion. -/
def birthWeight (S : Items n) (b : Fin n → ℝ) (t : ℝ) (l : Calendar.Log n) :=
  if consistentLog M f S b (∅,∅) l then Real.exp (-rankIntegral M S b t) else 0

theorem birthWeight_support {e : Fin n} (he : e ∉ S) (hs : bought l ⊆ S)
    (ht : InOrder l) (t β : ℝ)
    (h : ¬consistentLog M f S b (∅,∅) l) :
    birthWeight M f (insert e S) (Function.update b e β) t l = 0 :=
  ite_eq_right (fun hc => h (consistent_delete M f he hs ht hc))

end
end Secretary.General.Forecast.Rings
