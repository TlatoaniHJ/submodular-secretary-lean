import Secretary.RingFrozenSpan
import Secretary.RingReplay
import Secretary.GeneralOutput
import Secretary.Proposal

/-! Read the purchase decision of the counted general rule after
refresh. The two resampled tape coordinates do not affect any query
answer or the refreshed birth vector used as input to the tests. -/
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

variable (m : Data n) (S out : Items n) (e : Fin n) (t : ℝ) (b : Fin n → ℝ)

def trialData (m : Data n) (e : Fin n) (u v : ℝ) : Data n :=
  {m with coins :=
    (Function.update (Function.update m.coins.1 (e,.inr 1) u) (e,.inr 2) v,m.coins.2)}

def trial (u v : ℝ) :=
  ((General.tests (trialData m e u v) (insert e S) out e t
    (reply f m S out e) b).run M (insert e S)).1.1

def candidate :=
  e ∈ choices M (zeroed f) (insert e (General.visible S b t)) (m.purchases,m.positive)

def checksBirth (β : ℝ) :=
  ((Arrival.checkRows (updated m e (reply f m S out e)) (insert e S)
    (Function.update b e β) m.purchases.toList).run M (insert e S)).1 = true

variable {M f m S out e}

theorem reply_current (h : Sound M f m S out) (e : Fin n)
    {i : Fin n} (hi : i ∈ insert e S \ m.purchases) :
    reply f m S out e i = zeroed f (insert i m.positive) := by
  obtain ⟨hi,hn⟩ := Finset.mem_sdiff.mp hi
  have hv := Finset.insert_subset hi ((h.positive.trans h.subset).trans (Finset.subset_insert _ _))
  simp [reply,General.step,Batch.answers,request,hi,hn,Finset.inter_eq_left.mpr hv,zeroed]

theorem trial_nominees (h : Sound M f m S out) (hv₀ : m.purchases ⊆ General.visible S b t)
    (e : Fin n) :
    (Arrival.nominees m.purchases (insert e (General.visible S b t))
        (reply f m S out e) |>.run M (insert e S)).1 =
      choices M (zeroed f) (insert e (General.visible S b t)) (m.purchases,m.positive) := by
  have hv : insert e (General.visible S b t) ⊆ insert e S :=
    Finset.insert_subset_insert _ (Finset.filter_subset _ _)
  have h₁ := h.subset.trans (Finset.subset_insert e S)
  have h₂ := Arrival.nominees_ext M h₁ hv
    (u:=reply f m S out e) (v:=fun i => zeroed f (insert i m.positive))
    (fun i hi => reply_current h e
      (Finset.mem_sdiff.mpr ⟨hv (Finset.mem_sdiff.mp hi).1,(Finset.mem_sdiff.mp hi).2⟩))
  rw [h₂]
  unfold choices
  congr 1
  exact (Arrival.nominees_ext M (show m.purchases ⊆ insert e (General.visible S b t) from
    hv₀.trans (Finset.subset_insert _ _)) Finset.Subset.rfl (fun _ _ => rfl)).symm

theorem trial_bought (h : Sound M f m S out) (hv : m.purchases ⊆ General.visible S b t)
    (he : e ∉ S) (u v : ℝ) :
    e ∈ (trial M f m S out e t b u v).purchases ↔
      candidate M f m S e t b ∧ checksBirth M f m S out e b (horizon t * u) ∧
        v ≤ frozenChance M S b e t (horizon t * u) := by
  have hn : e ∉ m.purchases := fun hh => he (h.subset hh)
  have h₁ : (trialData m e u v).coins.1 (e,.inr 1) = u := by simp [trialData]
  have h₂ : (trialData m e u v).coins.1 (e,.inr 2) = v := by simp [trialData]
  have hp : (trialData m e u v).purchases = m.purchases := rfl
  have hr : updated (trialData m e u v) e (reply f m S out e) =
      updated m e (reply f m S out e) := rfl
  simp only [trial,General.tests,Finset.erase_insert he,Test.run_bind,h₁,h₂,hp,hr,
    trial_nominees t b h hv e,candidate,checksBirth,frozenChance,frozenSpan,Arrival.sigma]
  split
  next hc =>
    rw [Test.run_bind]
    dsimp only
    split
    next hy =>
      rw [Test.run_bind]
      dsimp only
      split <;> simp_all [Test.run,General.save]
    next => simp_all [Test.run,General.save]
  next => simp_all [Test.run,General.save]

theorem trial_reply (f : Objective n) (m : Data n) (S out : Items n) (e : Fin n) (u v : ℝ) :
    reply f (trialData m e u v) S out e = reply f m S out e := rfl

theorem trial_late (m : Data n) (S : Items n) (e : Fin n)
    (u v : ℝ) (ans : Fin n → ℝ) (l : List (Fin n)) (w : ℝ) :
    General.late (trialData m e u v) S e t ans l w b =
      General.late m S e t ans l w b := by
  have hp : (trialData m e u v).purchases = m.purchases := rfl
  have hc : (trialData m e u v).coins.2 = m.coins.2 := rfl
  induction l generalizing w b with
  | nil => rfl
  | cons j js ih => simp only [General.late,hp,hc,ih]

theorem trial_refresh (M : Constraint n) (m : Data n) (S : Items n) (e : Fin n)
    (u v : ℝ) (ans : Fin n → ℝ) :
    (refreshed (trialData m e u v) S e t ans).run M (insert e S) =
      (refreshed m S e t ans).run M (insert e S) := by
  have he (G) : early (trialData m e u v) e t G = early m e t G := by
    ext i
    simp [early,trialData]
  simp only [refreshed,he,trial_late]
  rfl

end
end Secretary.General.Forecast.Rings
