import Secretary.StopLabelBill

/-! Per-label charges at a potential stop. These are the probabilities
of the particular purchase on the indicated incoming history. -/
open Finset SubmodularSecretary MeasureTheory
namespace Secretary.RankStop
noncomputable section
open Profiles
variable {n k : ℕ}
open Calendar (visible)
open Residual (birthLaw unitBirth)


variable (p : Plan k) (f : Objective n) (S : Items n) (r : Purchases n) (x : Fin n)


variable (b : Fin n → ℝ)

open scoped Classical in
def eventBill (l : List Stop) (e : ℝ × ℝ) :=
  if (eligible p l e.1 ∧ e.2 ≤ keepProb p l e.1) ∧ proposedAt p f S r x l e.1 b
  then weightAt f (visible b) l [] r / stopRank p l e.1 else 0

def pointBill (w : Events ℝ) (e : ℝ × ℝ) := eventBill p f S r x b (picks p w) e

theorem eventBill_bounds (l : List Stop) (e : ℝ × ℝ) :
    eventBill p f S r x b l e ∈ Set.Icc (0:ℝ) 1 := by
  unfold eventBill
  split
  next h =>
    obtain ⟨h₀,h₁⟩ := weightAt_bounds f (visible b) l [] r
    have hr : (1:ℝ) ≤ stopRank p l e.1 := by exact_mod_cast h.1.1.2.2
    exact ⟨div_nonneg h₀ (by positivity),
      (div_le_self h₀ hr).trans h₁⟩
  · exact ⟨le_rfl,zero_le_one⟩

theorem eventBill_meas {Ω : Type} [MeasurableSpace Ω] {B : Ω → Fin n → ℝ}
    {l : Ω → List Stop} {e : Ω → ℝ × ℝ} (hb : Measurable B) (hl : Measurable l)
    (he : Measurable e) :
    Measurable (fun ω => eventBill p f S r x (B ω) (l ω) (e ω)) := by
  have hr := realCast_meas (stopRank_meas p hl he.fst)
  have hv : Measurable (fun ω => keepProb p (l ω) (e ω).1) :=
    hr.div (he.fst.const_mul _)
  exact Measurable.ite (((eligible_meas p hl he.fst).inter (measurableSet_le he.snd hv)).inter
    (proposedAt_meas p f S r x hl he.fst hb)) ((weightAt_meas f hb hl [] r).div hr)
      measurable_const

theorem eventBill_integral (hk : 0 < k) (l : List Stop) (t : ℝ) :
    (intensityCap p:ℝ) * (∫ u, eventBill p f S r x b l (t,u) ∂unitBirth) =
      buyAt p f S r x l t b := by
  by_cases h : eligible p l t ∧ proposedAt p f S r x l t b
  · let a := weightAt f (visible b) l [] r / stopRank p l t
    have he : (fun u => eventBill p f S r x b l (t,u)) =
        (Set.Iic (keepProb p l t)).indicator (fun _ => a) := by
      ext u
      by_cases hu : u ≤ keepProb p l t <;> simp [eventBill,h.1,h.2,hu,Set.indicator,a]
    rw [he,retain_indicator (keepProb_bounds p hk l h.1.1),← mul_assoc,keepProb_rate p hk]
    have hp : (0:ℝ) < stopRank p l t := by exact_mod_cast h.1.2.2
    simp only [buyAt,h,and_self,ite_true,a]
    rw [div_mul_div_comm,mul_comm t,mul_div_mul_left _ _ hp.ne']
  · have hh (u : ℝ) : eventBill p f S r x b l (t,u) = 0 := by
      unfold eventBill
      split
      next ha => exact (h ⟨ha.1.1,ha.2⟩).elim
      rfl
    simp [hh,buyAt,h]

end
end Secretary.RankStop
