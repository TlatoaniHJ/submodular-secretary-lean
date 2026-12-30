import Secretary.StopWeightMeas

/-! The two elementary contributions to an arrival decision. The
denominator concerns a history reached without the new item. The
numerator concerns a purchase of that item at a calendar stop. -/
open Finset SubmodularSecretary MeasureTheory
namespace Secretary.RankStop
noncomputable section
open Profiles
variable {n k : ℕ}
open Calendar (visible)
open Residual (birthLaw unitBirth)


variable (p : Plan k) (f : Objective n) (S : Items n) (r : Purchases n) (x : Fin n)


def absent (x : Fin n) (b : Fin n → ℝ) := Function.update b x 2

theorem absent_visible (b : Fin n → ℝ) {t : ℝ} (ht : t ≤ 1) :
    visible (absent x b) t = (visible b t).erase x := by
  ext i
  unfold visible
  rw [mem_erase,mem_filter,mem_filter]
  by_cases hi : i = x
  · subst i
    simp [absent,show ¬(2:ℝ) ≤ t by linarith]
  · simp [absent,hi]

theorem absent_update (b : Fin n → ℝ) (u : ℝ) :
    absent x (Function.update b x u) = absent x b := by simp [absent]

def roomAt (l : List Stop) (t : ℝ) (b : Fin n → ℝ) :=
  if (visible b t).erase x = S then weightAt f (visible (absent x b)) l [] r else 0

def proposedAt (l : List Stop) (t : ℝ) (b : Fin n → ℝ) : Prop :=
  (visible b t).erase x = S ∧ x ∈ live f r.toFinset (visible b t) (stopRank p l t)

open scoped Classical in
def buyAt (l : List Stop) (t : ℝ) (b : Fin n → ℝ) :=
  if eligible p l t ∧ proposedAt p f S r x l t b then
    weightAt f (visible b) l [] r / t else 0

theorem roomAt_bounds (l : List Stop) (t : ℝ) (b : Fin n → ℝ) :
    roomAt f S r x l t b ∈ Set.Icc (0:ℝ) 1 := by
  unfold roomAt
  split
  · exact weightAt_bounds _ _ _ _ _
  · exact ⟨le_rfl,zero_le_one⟩

theorem buyAt_bounds (l : List Stop) (t : ℝ) (b : Fin n → ℝ) :
    buyAt p f S r x l t b ∈ Set.Icc (0:ℝ) (1 / cutoffTime p) := by
  have hc := cutoffTime_pos p
  unfold buyAt
  split
  next h =>
    have ht := h.1.1
    obtain ⟨h₁,h₂⟩ := weightAt_bounds f (visible b) l [] r
    exact ⟨div_nonneg h₁ (hc.trans ht).le,div_le_div₀ zero_le_one h₂ hc ht.le⟩
  · exact ⟨le_rfl,by positivity⟩

theorem roomAt_update (l : List Stop) (t : ℝ) (b : Fin n → ℝ) (u : ℝ) :
    roomAt f S r x l t (Function.update b x u) = roomAt f S r x l t b := by
  have he : (visible (Function.update b x u) t).erase x = (visible b t).erase x := by
    ext i
    by_cases hi : i = x <;> simp [visible,hi]
  rw [roomAt,he,absent_update]
  rfl

end
end Secretary.RankStop
