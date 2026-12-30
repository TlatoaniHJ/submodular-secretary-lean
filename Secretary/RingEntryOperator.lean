import Secretary.RingWeightBounds

/-! A single transition on observable histories for a fixed next time,
including the sample, rejection and purchase branches. -/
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

open Master.History (Observes StateTest Path)
variable (S : Items n) (e : Fin n) (t : ℝ) {X : StateTest n} {B : ℝ}

def enter (X : StateTest n) : StateTest n :=
  fun b l => atEntry S e t X b l + purchaseStep M f S e t X b l

theorem enter_meas {Ω : Type} [MeasurableSpace Ω] {b : Ω → RaceRow n} {u : Ω → ℝ}
    {l : Ω → Calendar.Log n} (hb : Measurable b) (hu : Measurable u) (hl : Path l)
    (h : Observes B X) : Measurable (fun w => enter M f S e (u w) X (b w) (l w)) :=
  (h.1 ((project_meas _).comp (Master.History.update_meas hb e hu)) hl).add
    (purchaseStep_meas M f S e hb hu hl h)

variable {M f S e t} {xs : List (Fin n)} {c : RaceRow n}

theorem enter_obs (M : Constraint n) (f : Objective n)
    (he : e ∉ S) (ht : t ≤ 1) (h : Observes B X) :
    Observes (B+(B+B)) (enter M f S e t X) :=
  ⟨fun hb hl => enter_meas M f S e hb measurable_const hl h,
    fun b l => (norm_add_le _ _).trans
      (add_le_add (h.2 _ _) ((purchaseStep_obs M f he ht h).2 b l))⟩

theorem nextTime_mem (M : Constraint n) (hn : Nonnegative f) (hf : Submodular f)
    (hc : ∀ i, c i ∈ Icc (0:ℝ) 1) (hx : xs.Nodup) (he : e ∉ xs) :
    nextTime c xs ∈ Icc (0:ℝ) 1 := by
  have h := (List.nodup_cons.mpr ⟨he,hx⟩).length_le_card
  rw [List.length_cons,Fintype.card_fin] at h
  have hd : TapeBounded (0 : Draws n) := fun _ => ⟨le_rfl,zero_le_one⟩
  rw [← retime_time c (M:=M) hn hf 0 hx]
  exact clock_bounded _ hn hf (retime_bounded c _ hc hd) hx (execution_head_mem _ M hn hf hx h)

theorem fixed_entry (hn : Nonnegative f) (hf : Submodular f)
    (hc : ∀ i, c i ∈ Icc (0:ℝ) 1) (hx : xs.Nodup) (he : e ∉ xs)
    (h : Observes B X) :
    fixedMean M f c (xs ++ [e]) X =
      fixedReady M f c xs e (enter M (zeroed f) xs.toFinset e (nextTime c xs) X) := by
  let t := nextTime c xs
  have he' : e ∉ xs.toFinset := fun h => he (List.mem_toFinset.mp h)
  have ht := (nextTime_mem M hn hf hc hx he).2
  have h₁ := beforePurchase_fixed_int M f c xs e (entry_observes e xs.toFinset t h)
  have h₂ := beforePurchase_fixed_int M f c xs e (purchaseStep_obs M (zeroed f) he' ht h)
  have hh := fixed_transition (M:=M) hn hf hc hx he h
  dsimp only at hh
  rw [sub_eq_iff_eq_add.mp hh,add_comm]
  exact (integral_add h₁ h₂).symm

end
end Secretary.General.Forecast.Rings
