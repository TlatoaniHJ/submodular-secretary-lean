import Secretary.RingLogDeletion

/-! Insertion identity for the successful part of the actual online
transition. Allow arbitrary signed tests of the proposed birth. -/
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

variable {M f} {m : Data n} {S out : Items n} {e : Fin n} {l : Calendar.Log n}
variable {t : ℝ} (b : Fin n → ℝ)

theorem trial_consistent (h : Sound M f m S out) (hs : Stores (zeroed f) m S l)
    (hv : m.purchases ⊆ General.visible S b t) (he : e ∉ S)
    {β : ℝ} (hb : β ≤ horizon t) :
    consistentLog M (zeroed f) (insert e S) (Function.update b e β) (∅,∅) (l ++ [(t,e)]) ↔
      candidate M f m S e t b ∧ checksBirth M f m S out e b β := by
  have h₀ : (closeLog (zeroed f) (∅,∅) l).1 ⊆
      General.visible (insert e S) (Function.update b e β) t := by
    rw [hs.state,visible_insert b he,ite_eq_left hb]
    exact hv.trans (Finset.subset_insert ..)
  rw [consistent_snoc M _ h₀,proposes_insert M f hs he hb,checksBirth_iff M h hs,and_comm]

theorem trial_inserted (h : Sound M f m S out) (hs : Stores (zeroed f) m S l)
    (hv : m.purchases ⊆ General.visible S b t) (he : e ∉ S)
    (g : ℝ → ℝ) {β : ℝ} (hb : β ≤ horizon t) :
    (if candidate M f m S e t b then insertedGain M f m S out e t b g β else 0) =
      birthWeight M (zeroed f) (insert e S) (Function.update b e β) t (l ++ [(t,e)]) * g β := by
  rw [birthWeight,trial_consistent b h hs hv he hb]
  by_cases hc : candidate M f m S e t b
  · by_cases hp : checksBirth M f m S out e b β <;> simp [insertedGain,hc,hp]
  · simp [hc]

theorem trial_insert (h : Sound M f m S out) (hs : Stores (zeroed f) m S l)
    (hv : m.purchases ⊆ General.visible S b t) (he : e ∉ S)
    (ht : t ∈ Icc start 1) (ho : InOrder l) (g : ℝ → ℝ) :
    birthWeight M (zeroed f) S b t l *
      (∫ u in (0:ℝ)..1, ∫ v in (0:ℝ)..1, trialGain M f m S out e t b g u v) =
      speed t * ∫ β in (0:ℝ)..horizon t,
        birthWeight M (zeroed f) (insert e S) (Function.update b e β) t (l ++ [(t,e)]) * g β := by
  have hx : (∫ β in (0:ℝ)..horizon t,
        birthWeight M (zeroed f) (insert e S) (Function.update b e β) t (l ++ [(t,e)]) * g β) =
      ∫ β in (0:ℝ)..horizon t, if candidate M f m S e t b then
        insertedGain M f m S out e t b g β else 0 := by
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le (hor_mem ht.1).1]
    exact fun _ hβ => (trial_inserted b h hs hv he g hβ.2).symm
  rw [hx,birthWeight]
  split
  next hc =>
    rw [trial_integral b h hv he ht]
    by_cases hp : candidate M f m S e t b <;> simp [hp]
  next hc =>
    have hx (β : ℝ) : ¬checksBirth M f m S out e b β := by
      rw [checksBirth_iff M h hs]
      exact fun hy => hc (consistent_delete M _ he (hs.buyers.symm ▸ h.subset) ho hy)
    simp [insertedGain,hx]

theorem trial_birth (h : Sound M f m S out) (he : e ∉ S) (t u v : ℝ) :
    let r := trial M f m S out e t b u v
    r.birth = Function.update b e (if e ∈ r.purchases then horizon t * u else t) := by
  have hn : e ∉ m.purchases := fun hh => he (h.subset hh)
  have hp : (trialData m e u v).purchases = m.purchases := rfl
  have h₁ : (trialData m e u v).coins.1 (e,.inr 1) = u := by simp [trialData]
  simp only [trial,General.tests,Test.run_bind,h₁]
  split
  · rw [Test.run_bind]
    dsimp only
    split
    · rw [Test.run_bind]
      dsimp only
      split <;> simp [Test.run,General.save,hp,hn]
    · simp [Test.run,General.save,hp,hn]
  · simp [Test.run,General.save,hp,hn]

/-- Compare to always inserting the arrival with birth time t. This
observable includes the rejection branch and keeps the actual stored
birth times in both branches. -/
def trialChange (M : Constraint n) (f : Objective n) (m : Data n)
    (S out : Items n) (e : Fin n) (t : ℝ) (b : Fin n → ℝ) (l : Calendar.Log n)
    (X : (Fin n → ℝ) → Calendar.Log n → ℝ) (u v : ℝ) : ℝ :=
  let r := trial M f m S out e t b u v
  X r.birth (if e ∈ r.purchases then l ++ [(t,e)] else l) - X (Function.update b e t) l

theorem trial_change (h : Sound M f m S out) (hs : Stores (zeroed f) m S l)
    (hv : m.purchases ⊆ General.visible S b t) (he : e ∉ S)
    (ht : t ∈ Icc start 1) (ho : InOrder l) (X : (Fin n → ℝ) → Calendar.Log n → ℝ) :
    birthWeight M (zeroed f) S b t l *
      (∫ u in (0:ℝ)..1, ∫ v in (0:ℝ)..1, trialChange M f m S out e t b l X u v) =
      speed t * ∫ β in (0:ℝ)..horizon t,
        birthWeight M (zeroed f) (insert e S) (Function.update b e β) t (l ++ [(t,e)]) *
          (X (Function.update b e β) (l ++ [(t,e)]) - X (Function.update b e t) l) := by
  let g := fun β => X (Function.update b e β) (l ++ [(t,e)]) - X (Function.update b e t) l
  have heq : trialChange M f m S out e t b l X = trialGain M f m S out e t b g := by
    funext u v
    simp only [trialChange,trial_birth b h he,trialGain,g]
    split <;> simp
  rw [heq]
  exact trial_insert b h hs hv he ht ho g

end
end Secretary.General.Forecast.Rings
