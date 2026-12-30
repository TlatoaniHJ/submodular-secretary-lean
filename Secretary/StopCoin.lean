import Secretary.StopPlay

/-! The next independent uniform coordinate produces the specified
acceptance probability. The cap also holds on null seed events. -/
open Finset SubmodularSecretary MeasureTheory
namespace Secretary.RankStop
noncomputable section
open Profiles
variable {n k : ℕ}
open Calendar (visible)
open Residual (birthLaw unitBirth)


variable (p : Plan k) (f : Objective n) (S : Items n) (r : Purchases n) (x : Fin n)
open GeneralEveryK

variable (l : List (Fin n))

def playMean := ∫ z, playValue p f S r l z ∂birthLaw n

theorem playMean_cons (hx : x ∉ l) :
    playMean p f S r (x :: l) =
      playMean p f (insert x S) r l + acceptProb p f S r x *
        (playMean p f (insert x S) (x :: r) l - playMean p f (insert x S) r l) := by
  by_cases hc : r.length < k
  · let d := fun z => playValue p f (insert x S) (x :: r) l z -
        playValue p f (insert x S) r l z
    have he (z : Fin n → ℝ) : playValue p f S r (x :: l) z =
        playValue p f (insert x S) r l z +
        (if z x ≤ acceptProb p f S r x then d z else 0) := by
      rw [play_cons]
      by_cases hh : z x ≤ acceptProb p f S r x <;> simp [d,takeNow,hc,hh]
    have hd : Integrable d (birthLaw n) :=
      (play_int p f _ _ _).sub (play_int p f _ _ _)
    have hu : Integrable (fun z => if z x ≤ acceptProb p f S r x then d z else 0) (birthLaw n) :=
      hd.indicator (measurableSet_le (measurable_pi_apply _) measurable_const)
    have hi (z a) : d (Function.update z x a) = d z := by
      simp only [d,play_irrelevant p f _ _ x l hx]
    unfold playMean
    simp only [he]
    rw [integral_add (play_int _ _ _ _ _) hu,
      Residual.separate x d _ (acceptProb_bounds _ _ _ _ _) hi]
    unfold d
    rw [integral_sub (play_int _ _ _ _ _) (play_int _ _ _ _ _)]
  · unfold playMean
    simp [play_cons,takeNow,hc,acceptProb_cap p f S r x (le_of_not_gt hc)]

end
end Secretary.RankStop
