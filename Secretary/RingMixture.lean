import Secretary.RingTail

/-! An affine bound in the later birth probability for a weighted
combination of the retained and actual ranks. -/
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

variable (H G : Items n → Items n)

def mixture (s p t : ℝ) :=
  p * jointMean M f H G s t t + (1 - p) * level M f H s t

def debit (s p t : ℝ) :=
  factor s * invFactor t * speed t * mixture M f H G s p t

def intercept (s p : ℝ) :=
  speed s * (mixture M f H G s p s + p * deficit M f H G s s) - p * paid M f H s

def slope (s p : ℝ) :=
  p * speed s * (paid M f H s - speed s * deficit M f H G s s)

variable {s t p L : ℝ}

theorem mixture_int (s p L : ℝ) :
    IntervalIntegrable (mixture M f H G s p) volume s L :=
  ((retained_int M f H G s L).const_mul p).add
    ((level_mono M f H s).intervalIntegrable.const_mul (1-p))

theorem debit_int (hs : start ≤ s) (h : s ≤ L) (hL : L ≤ 1) (p : ℝ) :
    IntervalIntegrable (debit M f H G s p) volume s L :=
  (mixture_int M f H G s p L).continuousOn_mul
    (((continuousOn_const.mul inv_cont).mul speed_cont).mono (on_tail hs h hL))

theorem mixture_bound (hh : Antitone H) (hg : M.indep (G ∅) = true)
    (hd : Disjoint (G ∅) (H ∅)) (hp : p ∈ Icc (0:ℝ) 1) (hs : start ≤ s) (hst : s ≤ t) :
    speed t * mixture M f H G s p t ≤
      intercept M f H G s p + horizon t * slope M f H G s p := by
  have ht := start_lt.1.trans_le (hor_range (hs.trans hst)).1
  have ha := mul_le_mul_of_nonneg_left (diagonal_debit M f H G hh hg hd hs hst) hp.1
  have hb := mul_le_mul_of_nonneg_left (level_bound M f hh hs hst) (sub_nonneg.mpr hp.2)
  rw [speed,inv_mul_le_iff₀ ht]
  unfold intercept slope mixture speed
  refine (add_le_add ha hb).trans_eq ?_
  simp only [div_eq_mul_inv]
  ring

theorem debit_bound (hh : Antitone H) (hg : M.indep (G ∅) = true)
    (hd : Disjoint (G ∅) (H ∅)) (hp : p ∈ Icc (0:ℝ) 1) (hs : start ≤ s) (hst : s ≤ t) :
    debit M f H G s p t ≤ factor s *
      (invFactor t * intercept M f H G s p + moments t * slope M f H G s p) := by
  have hn : 0 ≤ factor s * invFactor t :=
    mul_nonneg (factor_gt hs).le (inv_nonneg.mpr (factor_gt (hs.trans hst)).le)
  rw [debit,mul_assoc]
  refine (mul_le_mul_of_nonneg_left (mixture_bound M f H G hh hg hd hp hs hst) hn).trans_eq ?_
  unfold moments
  ring

theorem debit_integral (hh : Antitone H) (hg : M.indep (G ∅) = true)
    (hd : Disjoint (G ∅) (H ∅)) (hp : p ∈ Icc (0:ℝ) 1)
    (hs : start ≤ s) (h : s ≤ L) (hL : L ≤ 1) :
    (∫ t in s..L, debit M f H G s p t) ≤
      gammaL L s * intercept M f H G s p + momentL L s * slope M f H G s p := by
  have hi := (inv_cont.mono (on_tail hs h hL)).intervalIntegrable (μ:=volume)
  have hm : IntervalIntegrable moments volume s L :=
    hi.continuousOn_mul horizon_cont.continuousOn
  have ha := hi.mul_const (intercept M f H G s p)
  have hb := hm.mul_const (slope M f H G s p)
  refine (intervalIntegral.integral_mono_on h (debit_int M f H G hs h hL p)
    ((ha.add hb).const_mul (factor s))
    (fun t ht => debit_bound M f H G hh hg hd hp hs ht.1)).trans_eq ?_
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add ha hb,
    intervalIntegral.integral_mul_const,intervalIntegral.integral_mul_const]
  unfold gammaL momentL tail
  ring

end
end Secretary.General.Forecast.Rings
