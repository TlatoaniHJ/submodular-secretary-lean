import Secretary.RingFixedPrefix

/-! A transition identity at fixed clocks on arbitrary histories.
The test can use both the actual stored births and the full log. -/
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

open Master.History (StateTest Observes)
variable {M f} {xs : List (Fin n)} {e : Fin n} {c : RaceRow n}

theorem redraw_bounded {d : Draws n} (hd : TapeBounded d)
    (e : Fin n) {u v : ℝ} (hu : u ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1) :
    TapeBounded (redraw e u v d) := by
  intro a
  simp only [redraw,Function.update_apply]
  split
  · exact hv
  split
  · exact hu
  · exact hd _

def fixedMean (M : Constraint n) (f : Objective n) (c : RaceRow n)
    (xs : List (Fin n)) (X : StateTest n) :=
  ∫ d, atPrefix M f xs X (retime c d) ∂draws n

def fixedReady (M : Constraint n) (f : Objective n) (c : RaceRow n)
    (xs : List (Fin n)) (e : Fin n) (X : StateTest n) :=
  ∫ d, beforePurchase M f xs e X (retime c d) ∂draws n

def purchaseStep (M : Constraint n) (f : Objective n) (S : Items n)
    (e : Fin n) (t : ℝ) (X : StateTest n) : StateTest n :=
  fun b l => if start < t then arrivalChange M f S b l e t X else 0

theorem fixed_transition (hn : Nonnegative f) (hf : Submodular f)
    (hc : ∀ i, c i ∈ Icc (0:ℝ) 1) (hx : xs.Nodup) (he : e ∉ xs)
    {B : ℝ} {X : StateTest n} (h : Observes B X) :
    let t := nextTime c xs
    fixedMean M f c (xs ++ [e]) X -
      fixedReady M f c xs e (atEntry xs.toFinset e t X) =
      fixedReady M f c xs e (purchaseStep M (zeroed f) xs.toFinset e t X) := by
  have h₁ := atPrefix_int M f c (xs ++ [e]) h
  have h₂ := beforePurchase_fixed_int M f c xs e (entry_observes e xs.toFinset (nextTime c xs) h)
  dsimp only [fixedMean,fixedReady]
  rw [← integral_sub h₁ h₂]
  refine (resample_coins e (h₁.sub h₂)).trans ?_
  apply integral_congr_ae
  filter_upwards [tapeBounded_ae n] with d hd
  rw [beforePurchase,purchaseStep,← retime_time c (M:=M) hn hf d hx,
    ← actualChange_integral hn hf _ (retime_bounded c d hc hd) hx he X]
  apply intervalIntegral.integral_congr
  rw [Set.uIcc_of_le zero_le_one]
  intro u hu
  apply intervalIntegral.integral_congr
  rw [Set.uIcc_of_le zero_le_one]
  intro v hv
  have hh := prefix_entry_change (M:=M) hn hf
    (retime_bounded c _ hc (redraw_bounded hd e hu hv)) hx he X
  rw [retime_time c hn hf _ hx,retime_redraw] at hh
  simp only [Pi.sub_apply,retime_time c hn hf _ hx,retime_redraw]
  exact hh

theorem fixed_refresh (hn : Nonnegative f) (hf : Submodular f)
    (c : RaceRow n) (hx : xs.Nodup) (he : e ∉ xs)
    {B : ℝ} {X : StateTest n} (h : Observes B X) :
    fixedReady M f c xs e X =
      ∫ d, countedAverage M f (cacheAfter M f (retime c d) xs) xs.toFinset
        (outAfter M f (retime c d) xs) e (nextTime c xs)
        (fun b => X b (programLog M f (retime c d) xs)) ∂draws n := by
  refine (resample_rows e (beforePurchase_fixed_int M f c xs e h)).trans ?_
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro d
  unfold countedAverage
  apply congrArg rowAverage
  funext u v
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro x
  obtain ⟨hm,ho,hl⟩ := rows_prefix (M:=M) e x u v hn hf (retime c d) hx he
  simp only [beforePurchase,retime_time c hn hf _ hx,prefixBirth]
  rw [retime_rows,hm,ho,hl]
  rfl

theorem fixed_sample (hn : Nonnegative f) (hf : Submodular f)
    (c : RaceRow n) (hx : xs.Nodup) (he : e ∉ xs)
    (ht : nextTime c xs ≤ start) (X : StateTest n) :
    fixedMean M f c (xs ++ [e]) X =
      fixedMean M f c xs (atEntry xs.toFinset e (nextTime c xs) X) := by
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro d
  have hh := retime_time c (M:=M) hn hf d hx
  dsimp only
  rw [sample_prefix hn hf hx he (hh.trans_le ht),hh]

end
end Secretary.General.Forecast.Rings
