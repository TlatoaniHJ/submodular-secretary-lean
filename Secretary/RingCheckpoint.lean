import Secretary.RingUniform
import Secretary.RingProfile

/-! Reduction of the sixteen truncated comparisons to the payment
inequality for the replay. The rank and scalar coefficients are exact. -/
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

def cash (L s : ℝ) :=
  deriv (G M f) s + gammaL L s * deriv (N M f d) s -
    (1 - speed s * gammaL L s) * V M f d s - etaL L s * J M f d s

def PaymentsBound : Prop :=
  ∀ c ∈ checkpoints,
    (∫ s in start..day c.last, rankPayment M f d (day c.last) (day c.switch) s) ≤
      ∫ s in start..day c.last, cash M f d (day c.last) s

variable {f d} {O : Items n} {L u s : ℝ}

theorem cash_int (hn : Normalized f) (hp : Nonnegative f) (hf : Submodular f)
    (hd : Caps f O d) (ho : Best M f O) (hL : L ∈ region) :
    FiniteInt (cash M f d L) := by
  have hi := inputs M hn hp hf hd ho
  have hg : ContinuousOn (gammaL L) region :=
    factor_cont.continuousOn.mul (tail_cont inv_cont.intervalIntegrable hL)
  have hpr : ContinuousOn prices region :=
    (speed_cont.mul (continuousOn_const.sub horizon_cont.continuousOn)).mul inv_cont
  have he : ContinuousOn (etaL L) region :=
    speed_cont.mul ((continuousOn_const.sub horizon_cont.continuousOn).sub
      (factor_cont.continuousOn.mul (tail_cont hpr.intervalIntegrable hL)))
  have hw := (continuousOn_const (c:=(1:ℝ))).sub (speed_cont.mul hg)
  exact ((hi.g.add (hi.n.continuousOn_mul hg)).sub ((V_int M d hf).continuousOn_mul hw)).sub
    (hi.j.continuousOn_mul he)

theorem comparison_lower (hn : Normalized f) (hp : Nonnegative f) (hf : Submodular f)
    (hd : Caps f O d) (ho : Best M f O)
    (hu : start ≤ u) (hs : start ≤ s) (h : s ≤ L) (hL : L ≤ 3/4) :
    cash M f d L s - rankPayment M f d L u s ≤
      ordinary (profile M f O d) (f O) L u s := by
  have he := rank_height M f d hn hf hd ho.1 hu hs h hL
  rw [ordinary_rank,profile_potential]
  simp only [profile,N_eq M hn hp hf hd ho
    (show s ∈ Icc start 1 from ⟨hs,h.trans (hL.trans (by norm_num))⟩),cash]
  linarith only [he]

theorem comparisons_of_payments (hn : Normalized f) (hp : Nonnegative f) (hf : Submodular f)
    (hd : Caps f O d) (ho : Best M f O) (hb : PaymentsBound M f d) :
    Comparisons (profile M f O d) (f O) := by
  intro c hc
  obtain ⟨hu,hul,hl⟩ := checkpoint_range hc
  have h := hu.trans hul
  have hL : day c.last ≤ 1 := hl.trans (by norm_num)
  have hr : day c.last ∈ region := by rw [region,uIcc_of_le span]; exact ⟨h,hL⟩
  have hsub := on_tail le_rfl h hL
  have hi := (cash_int M hn hp hf hd ho hr).mono_set hsub
  have hj := rankPayment_int M f d hd.nonneg hu h hL
  have hk := ((inputs M hn hp hf hd ho).ordinary_int (f O) (day c.switch) hr).mono_set hsub
  have he := intervalIntegral.integral_mono_on h (hi.sub hj) hk
    (fun s hs => comparison_lower M hn hp hf hd ho hu hs.1 hs.2 hl)
  rw [intervalIntegral.integral_sub hi hj] at he
  exact (sub_nonneg.mpr (hb c hc)).trans he

theorem estimates_of_payments (hn : Normalized f) (hp : Nonnegative f) (hf : Submodular f)
    (hd : Caps f O d) (ho : Best M f O) (hb : PaymentsBound M f d)
    (hfc : ∀ᵐ t ∂window, Forecasts (profile M f O d) (f O) t) :
    Estimates M f O d :=
  ⟨comparisons_of_payments M hn hp hf hd ho hb,hfc⟩

end
end Secretary.General.Forecast.Rings
