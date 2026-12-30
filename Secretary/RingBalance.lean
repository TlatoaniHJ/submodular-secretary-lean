import Secretary.RingFactor

/-! A payment identity at a fixed outer horizon. Reversing the three
time integrals gives exactly the cash term of each checkpoint. -/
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

variable (d : Fin n → ℝ)

def balance (s t : ℝ) := horizon t * (V M f d s - N M f d s) + (1 - horizon t) * J M f d s

def income (t : ℝ) :=
  deriv (G M f) t - speed t * balance M f d t t +
    speed t * invFactor t * ∫ s in start..t, speed s * factor s * balance M f d s t

def weighted (g : ℝ → ℝ) (s : ℝ) := speed s * factor s * g s

def netValue (s : ℝ) := V M f d s - N M f d s

theorem balance_eq {s t : ℝ} (hs : start ≤ s) (h : s ≤ t) :
    balance M f d s t = G M f s +
      (∫ z, ∑ i, contribution M f d s (horizon t) i z ∂joint n) - N M f d s := by
  rw [born_identity M f d (hor_mem (hs.trans h)) (horizon_mono h),balance,J]
  ring

theorem weighted_int {g : ℝ → ℝ} (hi : FiniteInt g) : FiniteInt (weighted g) :=
  hi.continuousOn_mul (speed_cont.mul factor_cont.continuousOn)

theorem prices_cont : ContinuousOn prices region :=
  (speed_cont.mul (continuousOn_const.sub horizon_cont.continuousOn)).mul inv_cont

variable {f d} {O : Items n} {L t : ℝ}

theorem netValue_int (hn : Normalized f) (hf : Submodular f) (hd : Caps f O d) :
    FiniteInt (netValue M f d) :=
  (V_int M d hf).sub (N_mono M hn hf hd).intervalIntegrable

theorem balance_integral (hn : Normalized f) (hf : Submodular f) (hd : Caps f O d)
    (ht : t ∈ Icc start 1) :
    (∫ s in start..t, speed s * factor s * balance M f d s t) =
      horizon t * cum start (weighted (netValue M f d)) t +
        (1 - horizon t) * cum start (weighted (J M f d)) t := by
  have hu := on_tail le_rfl ht.1 ht.2
  have hi := (weighted_int (netValue_int M hn hf hd)).mono_set hu
  have hj := (weighted_int (g:=J M f d) (J_mono M f d hn hf hd).intervalIntegrable).mono_set hu
  rw [cum,cum,← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (hi.const_mul _) (hj.const_mul _)]
  apply intervalIntegral.integral_congr
  intro s _
  dsimp only [balance,weighted,netValue]
  ring

theorem income_eq (hn : Normalized f) (hp : Nonnegative f) (hf : Submodular f)
    (hd : Caps f O d) (ho : Best M f O) (hL : L ≤ 1) (ht : t ∈ Icc start L) :
    income M f d t = cash M f d L t +
      transfer start L invFactor (weighted (netValue M f d)) t +
      transfer start L prices (weighted (J M f d)) t +
      transfer start L (discount L) (deriv (N M f d)) t := by
  have ha : t ∈ Icc start 1 := ⟨ht.1,ht.2.trans hL⟩
  have he : speed t * horizon t = 1 :=
    inv_mul_cancel₀ (start_lt.1.trans_le (hor_range ht.1).1).ne'
  rw [income,balance_integral M hn hf hd ha]
  simp only [transfer,discount_tail ht.1 ht.2 hL,N_eq M hn hp hf hd ho ha,cash,
    balance,discount,gammaL,etaL]
  rw [show prices t = speed t * (1 - horizon t) * invFactor t from rfl]
  simp only [weighted,netValue]
  linear_combination (invFactor t * cum start (weighted (netValue M f d)) t -
    (V M f d t - N M f d t)) * he

theorem income_integral (hn : Normalized f) (hp : Nonnegative f) (hf : Submodular f)
    (hd : Caps f O d) (ho : Best M f O) (h : start ≤ L) (hL : L ≤ 1) :
    IntervalIntegrable (income M f d) volume start L ∧
      (∫ t in start..L, income M f d t) = ∫ t in start..L, cash M f d L t := by
  have hr : L ∈ region := by rw [region,uIcc_of_le span]; exact ⟨h,hL⟩
  have hu := on_tail le_rfl h hL
  have hc := (cash_int M hn hp hf hd ho hr).mono_set hu
  obtain ⟨hi,hi0⟩ := transfer_zero h (inv_cont.intervalIntegrable.mono_set hu)
    ((weighted_int (netValue_int M hn hf hd)).mono_set hu)
  obtain ⟨hj,hj0⟩ := transfer_zero h (prices_cont.intervalIntegrable.mono_set hu)
    ((weighted_int (g:=J M f d) (J_mono M f d hn hf hd).intervalIntegrable).mono_set hu)
  obtain ⟨hk,hk0⟩ := transfer_zero h ((discount_cont hr).intervalIntegrable.mono_set hu)
    ((N_ac M hn hp hf hd ho).intervalIntegrable_deriv.mono_set hu)
  constructor
  · refine IntervalIntegrable.congr ?_ (((hc.add hi).add hj).add hk)
    intro t ht
    rw [uIoc_of_le h] at ht
    exact (income_eq M hn hp hf hd ho hL (Ioc_subset_Icc_self ht)).symm
  trans ∫ t in start..L, cash M f d L t +
      transfer start L invFactor (weighted (netValue M f d)) t +
      transfer start L prices (weighted (J M f d)) t +
      transfer start L (discount L) (deriv (N M f d)) t
  · apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le h] at ht
    exact income_eq M hn hp hf hd ho hL ht
  rw [intervalIntegral.integral_add ((hc.add hi).add hj) hk,
    intervalIntegral.integral_add (hc.add hi) hj,intervalIntegral.integral_add hc hi,
    hi0,hj0,hk0,add_zero,add_zero,add_zero]

end
end Secretary.General.Forecast.Rings
