import Secretary.Combination
import Secretary.TriangleSwap

/-! Fubini identities used to reverse the forecast rows and price the
cumulative gains in mg:lem:combine. -/
open MeasureTheory Set
namespace Secretary.General.Combination
noncomputable section

variable {a b : ℝ} {w f : ℝ → ℝ}

def tail (b : ℝ) (w : ℝ → ℝ) (s : ℝ) := ∫ t in s..b, w t
def cum (a : ℝ) (f : ℝ → ℝ) (s : ℝ) := ∫ t in a..s, f t

theorem reverse_price (hab : a ≤ b) (hw : IntervalIntegrable w volume a b)
    (hf : IntervalIntegrable f volume a b) :
    IntervalIntegrable (fun t => w t * cum a f t) volume a b ∧
    IntervalIntegrable (fun t => f t * tail b w t) volume a b ∧
    (∫ t in a..b, w t * cum a f t) = ∫ t in a..b, f t * tail b w t := by
  have : IsFiniteMeasure (Master.Allocation.boxLaw a b) :=
    ⟨by simp [Master.Allocation.boxLaw,Real.volume_Ioc]⟩
  have h := Master.Allocation.swap (F := fun t s => w t * f s) hab
    (Integrable.mul_prod hw.1 hf.1)
  simp only [intervalIntegral.integral_const_mul,intervalIntegral.integral_mul_const] at h
  simpa only [mul_comm (f _) _,cum,tail] using h

theorem reverse_row (hab : a ≤ b) {ρ Γ : ℝ → ℝ}
    (hr : IntervalIntegrable (fun t => ρ t / Γ t) volume a b)
    (hg : IntervalIntegrable (fun t => Γ t * f t) volume a b) :
    (∫ t in a..b, ρ t * (∫ s in a..t, Γ s / Γ t * f s)) =
      ∫ s in a..b, (Γ s * tail b (fun t => ρ t / Γ t) s) * f s := by
  have h := (reverse_price hab hr hg).2.2
  apply Eq.trans _ (h.trans _)
  · apply intervalIntegral.integral_congr
    intro t _
    simp only [cum,div_eq_mul_inv,show ∀ s, Γ s * (Γ t)⁻¹ * f s =
      (Γ t)⁻¹ * (Γ s * f s) from fun s => by ring,intervalIntegral.integral_const_mul,mul_assoc]
  · apply intervalIntegral.integral_congr
    intro s _
    exact mul_right_comm _ _ _

def transfer (a b : ℝ) (w f : ℝ → ℝ) (t : ℝ) :=
  w t * cum a f t - f t * tail b w t

theorem transfer_zero (hab : a ≤ b) (hw : IntervalIntegrable w volume a b)
    (hf : IntervalIntegrable f volume a b) :
    IntervalIntegrable (transfer a b w f) volume a b ∧ (∫ t in a..b, transfer a b w f t) = 0 := by
  obtain ⟨hl,hr,he⟩ := reverse_price hab hw hf
  refine ⟨hl.sub hr,?_⟩
  unfold transfer
  rw [intervalIntegral.integral_sub hl hr,he,sub_self]

/-- Coefficients before eliminating cumulative G and N. The term Q
multiplies G−N. The entry base is the lower bound on the reference value
as a fraction of OPT, namely one minus the visible ring probability. -/
structure Direct where
  g : ℝ → ℝ
  n : ℝ → ℝ
  v : ℝ → ℝ
  phi : ℝ → ℝ
  j : ℝ → ℝ
  z : ℝ → ℝ
  N : ℝ → ℝ
  Q : ℝ → ℝ
  rhs : ℝ → ℝ
  base : ℝ → ℝ

def effective (a b : ℝ) (D : Direct) : Weights where
  g s := D.g s + tail b D.Q s
  n s := D.n s + tail b (fun t => D.N t - D.Q t) s
  v := D.v
  phi := D.phi
  j := D.j
  z := ∫ t in a..b, D.z t
  rhs := ∫ t in a..b, D.rhs t - D.base t * D.v t

def margin (a opt : ℝ) (D : Direct) (X : Profile) (t : ℝ) :=
  D.g t * X.g t + D.n t * X.n t + D.v t * (X.v t + D.base t * opt) +
    D.phi t * X.phi t + D.j t * X.j t + D.z t * X.z +
    D.N t * cum a X.n t + D.Q t * (cum a X.g t - cum a X.n t) - D.rhs t * opt

def core (W : Weights) (X : Profile) (t : ℝ) :=
  rates W X t + X.v t * W.v t + X.phi t * W.phi t + X.j t * W.j t

theorem split_margin (a b opt : ℝ) (D : Direct) (X : Profile) (t : ℝ) :
    margin a opt D X t = core (effective a b D) X t + X.z * D.z t -
      (D.rhs t - D.base t * D.v t) * opt +
      transfer a b D.Q X.g t + transfer a b (fun s => D.N s - D.Q s) X.n t := by
  simp only [margin,core,rates,effective,transfer]
  ring

structure Regular (a b : ℝ) (D : Direct) (X : Profile) : Prop where
  g : IntervalIntegrable X.g volume a b
  n : IntervalIntegrable X.n volume a b
  q : IntervalIntegrable D.Q volume a b
  N : IntervalIntegrable D.N volume a b
  z : IntervalIntegrable D.z volume a b
  rhs : IntervalIntegrable (fun t => D.rhs t - D.base t * D.v t) volume a b
  ratesInt : IntervalIntegrable (rates (effective a b D) X) volume a b
  excess : IntervalIntegrable (fun t => X.v t * D.v t) volume a b
  residual : IntervalIntegrable (fun t => X.phi t * D.phi t) volume a b
  price : IntervalIntegrable (fun t => X.j t * D.j t) volume a b

theorem weighted_of_direct (hab : a ≤ b) {D : Direct} {X : Profile} {opt : ℝ}
    (h : Regular a b D X) (hm : 0 ≤ ∫ t in a..b, margin a opt D X t) :
    Weighted a b opt (effective a b D) X := by
  refine ⟨h.ratesInt,h.excess,h.residual,h.price,?_⟩
  obtain ⟨hg,hg'⟩ := transfer_zero hab h.q h.g
  obtain ⟨hn,hn'⟩ := transfer_zero hab (h.N.sub h.q) h.n
  have hc : IntervalIntegrable (core (effective a b D) X) volume a b :=
    ((h.ratesInt.add h.excess).add h.residual).add h.price
  have hz := h.z.const_mul X.z
  have hr := h.rhs.mul_const opt
  have hl := (hc.add hz).sub hr
  simp only [split_margin a b] at hm
  rw [intervalIntegral.integral_add (hl.add hg) hn,hn',add_zero,
    intervalIntegral.integral_add hl hg,hg',add_zero,
    intervalIntegral.integral_sub (hc.add hz) hr,intervalIntegral.integral_add hc hz,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_mul_const] at hm
  exact sub_nonneg.mp hm

end
end Secretary.General.Combination
