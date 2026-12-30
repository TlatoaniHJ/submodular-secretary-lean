import Secretary.StopBirthCapacity

/-! Integrate out the physical time, the calendar and the other
births. The acceptance probability is zero off the supporting mass. -/
open Finset SubmodularSecretary MeasureTheory
namespace Secretary.RankStop
noncomputable section
open Profiles
variable {n k : ℕ}
open Calendar (visible)
open Residual (birthLaw unitBirth)


variable (p : Plan k) (f : Objective n) (S : Items n) (r : Purchases n) (x : Fin n)


abbrev Trial (n : ℕ) := ℝ × Events ℝ × (Fin n → ℝ)

def trialLaw (p : Plan k) (n : ℕ) := unitBirth.prod ((pathLaw p).prod (birthLaw n))

instance trial_probability : IsProbabilityMeasure (trialLaw p n) := by
  unfold trialLaw
  infer_instance

def supply (z : Trial n) := roomAt f S r x (pathAt p z.1 z.2.1) z.1 z.2.2

def demand (z : Trial n) := buyAt p f S r x (pathAt p z.1 z.2.1) z.1 z.2.2

theorem supply_int : Integrable (supply p f S r x) (trialLaw p n) :=
  integral_bounded (roomAt_meas _ _ _ _ (pathAt_meas p measurable_fst measurable_snd.fst)
    measurable_fst measurable_snd.snd) (fun _ => roomAt_bounds _ _ _ _ _ _ _)

theorem demand_int : Integrable (demand p f S r x) (trialLaw p n) :=
  integral_bounded (buyAt_meas _ _ _ _ _ (pathAt_meas p measurable_fst measurable_snd.fst)
    measurable_fst measurable_snd.snd) (fun _ => buyAt_bounds _ _ _ _ _ _ _ _)

def arrivals := ∫ z, supply p f S r x z ∂trialLaw p n
def purchases := ∫ z, demand p f S r x z ∂trialLaw p n

theorem trial_integral {F : Trial n → ℝ} (h : Integrable F (trialLaw p n)) :
    (∫ z, F z ∂trialLaw p n) =
      ∫ t, ∫ w, ∫ b, F (t,w,b) ∂birthLaw n ∂pathLaw p ∂unitBirth := by
  unfold trialLaw at *
  rw [integral_prod _ h]
  apply integral_congr_ae
  exact h.prod_right_ae.mono fun t ht => integral_prod _ ht

theorem purchases_nonneg : 0 ≤ purchases p f S r x :=
  integral_nonneg fun _ => (buyAt_bounds _ _ _ _ _ _ _ _).1

theorem capacity : purchases p f S r x ≤ arrivals p f S r x := by
  have hd := demand_int p f S r x
  have hs := supply_int p f S r x
  unfold trialLaw at hd hs
  unfold purchases arrivals trialLaw
  rw [integral_prod _ hd,integral_prod _ hs]
  apply integral_mono_ae hd.integral_prod_left hs.integral_prod_left
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc (a := (0:ℝ)) (b := 1)),
    hd.prod_right_ae,hs.prod_right_ae] with t ht hi hj
  rw [integral_prod _ hi,integral_prod _ hj]
  exact integral_mono hi.integral_prod_left hj.integral_prod_left
    (fun w => birth_capacity p f S r x (pathAt p t w) ht)

def acceptProb := purchases p f S r x / arrivals p f S r x

theorem acceptProb_bounds : acceptProb p f S r x ∈ Set.Icc (0:ℝ) 1 := by
  have h := purchases_nonneg p f S r x
  have hu := capacity p f S r x
  unfold acceptProb
  refine ⟨div_nonneg h (h.trans hu),?_⟩
  rcases (h.trans hu).eq_or_lt with hz|hp
  · simp [← hz]
  · exact (div_le_one hp).mpr hu

theorem acceptProb_balance :
    arrivals p f S r x * acceptProb p f S r x = purchases p f S r x := by
  unfold acceptProb
  by_cases hz : arrivals p f S r x = 0
  · rw [hz,zero_mul]
    exact le_antisymm (purchases_nonneg p f S r x) ((capacity p f S r x).trans hz.le)
  · exact mul_div_cancel₀ _ hz

end
end Secretary.RankStop
