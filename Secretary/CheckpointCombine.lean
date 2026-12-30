import Secretary.ForecastIntegrals

/-! Integrating the checkpoint rows and the common forecast form. -/
open Set MeasureTheory
namespace Secretary.General.Enclosure.Program
open Combination Forecast
noncomputable section

def gammaL (L t : ℝ) := factor t * tail L invFactor t
def momentL (L t : ℝ) := factor t * tail L moments t
def etaL (L t : ℝ) := speed t * (1 - horizon t - factor t * tail L prices t)

def comparison (X : Profile) (opt L m r t : ℝ) :=
  let w := 1 - speed t * gammaL L t
  let α := w + horizon t * min (m * speed t * momentL L t - r) 0
  let ν := m * (speed t * momentL L t - gammaL L t)
  X.g t + gammaL L t * X.n t - w * potential X opt t - α * X.phi t +
    ν * cum start X.n t - etaL L t * X.j t

/-- Integrand of the truncated comparison, with the actual rank taking over at u. -/
def ordinary (X : Profile) (opt L u t : ℝ) :=
  if t < u then comparison X opt L (speed t) 1 t
  else comparison X opt L 0 (factor u * invFactor t) t

theorem dot_zero (X : Profile) (opt t : ℝ) : dot X opt t 0 = 0 := by
  change dot X opt t ⟨0,0,0,0,0,0,0,0,0⟩ = 0
  simp [dot]

theorem dot_checkpoint (X : Profile) (opt t : ℝ) (c : Checkpoint) :
    dot X opt t (checkpointRow c t) = if t < day c.last then
      (c.weight : ℝ) / 10^12 * ordinary X opt (day c.last) (day c.switch) t else 0 := by
  unfold checkpointRow ordinary
  split_ifs <;> first | exact dot_zero X opt t | (simp only [dot,comparison,gammaL,momentL,etaL]; ring)

variable {L u opt : ℝ} {X : Profile}

theorem tail_cont {f : ℝ → ℝ} (hf : FiniteInt f) (hL : L ∈ region) :
    ContinuousOn (tail L f) region := by
  apply (intervalIntegral.continuousOn_primitive_interval' hf hL).neg.congr
  intro t _
  exact intervalIntegral.integral_symm _ _

theorem Inputs.comparison_int (hi : Inputs X) (opt : ℝ) (hL : L ∈ region)
    {m r : ℝ → ℝ} (hm : ContinuousOn m region) (hr : ContinuousOn r region) :
    FiniteInt (fun t => comparison X opt L (m t) (r t) t) := by
  have hc : ContinuousOn moments region := horizon_cont.continuousOn.mul inv_cont
  have hp : ContinuousOn prices region :=
    (speed_cont.mul (continuousOn_const.sub horizon_cont.continuousOn)).mul inv_cont
  have hg : ContinuousOn (gammaL L) region :=
    factor_cont.continuousOn.mul (tail_cont inv_cont.intervalIntegrable hL)
  have ht : ContinuousOn (momentL L) region :=
    factor_cont.continuousOn.mul (tail_cont hc.intervalIntegrable hL)
  have he : ContinuousOn (etaL L) region :=
    speed_cont.mul ((continuousOn_const.sub horizon_cont.continuousOn).sub
      (factor_cont.continuousOn.mul (tail_cont hp.intervalIntegrable hL)))
  have hw := (continuousOn_const (c:=(1:ℝ))).sub (speed_cont.mul hg)
  have ha := hw.add (horizon_cont.continuousOn.mul
    ((((hm.mul speed_cont).mul ht).sub hr).inf (continuousOn_const (c:=(0:ℝ)))))
  have hn := hm.mul ((speed_cont.mul ht).sub hg)
  exact ((((hi.g.add (hi.n.continuousOn_mul hg)).sub ((hi.potential_int opt).continuousOn_mul hw)).sub
    (hi.phi.continuousOn_mul ha)).add (hn.mul (cum_cont hi.n)).intervalIntegrable).sub
      (hi.j.continuousOn_mul he)

theorem Inputs.ordinary_int (hi : Inputs X) (opt u : ℝ) (hL : L ∈ region) :
    FiniteInt (ordinary X opt L u) :=
  int_choose (P:=fun t => t < u) measurableSet_Iio
    (hi.comparison_int opt hL speed_cont continuousOn_const)
    (hi.comparison_int opt hL continuousOn_const (continuousOn_const.mul inv_cont))

/-- Only the pairs in the certificate are needed. -/
def Comparisons (X : Profile) (opt : ℝ) :=
  ∀ c ∈ checkpoints, 0 ≤ ∫ t in start..day c.last,
    ordinary X opt (day c.last) (day c.switch) t

theorem checkpoint_range {c : Checkpoint} (hc : c ∈ checkpoints) :
    start ≤ day c.switch ∧ day c.switch ≤ day c.last ∧ day c.last ≤ 3/4 := by
  obtain ⟨ha,hb,hd⟩ := checkpoint_dates c hc
  have ha' : (405:ℝ) ≤ c.switch := by exact_mod_cast ha
  have hb' : (c.switch:ℝ) ≤ c.last := by exact_mod_cast hb
  have hd' : (c.last:ℝ) ≤ 750 := by exact_mod_cast hd
  unfold day start
  constructor
  · linarith
  constructor <;> linarith

def PositiveIntegral (f : ℝ → ℝ) := FiniteInt f ∧ 0 ≤ ∫ t in start..1, f t

theorem PositiveIntegral.add {f g : ℝ → ℝ} (hf : PositiveIntegral f)
    (hg : PositiveIntegral g) : PositiveIntegral (fun t => f t + g t) := by
  refine ⟨hf.1.add hg.1,?_⟩
  rw [intervalIntegral.integral_add hf.1 hg.1]
  exact add_nonneg hf.2 hg.2

theorem truncated {f : ℝ → ℝ} (hf : FiniteInt f) (hL : L ∈ Icc start 1)
    (hp : 0 ≤ ∫ t in start..L, f t) {w : ℝ} (hw : 0 ≤ w) :
    PositiveIntegral (fun t => if t < L then w * f t else 0) := by
  have ha : L ∈ region := by rwa [region,uIcc_of_le span]
  let q := fun t => if t < L then w * f t else 0
  have he : EqOn (fun t => w * f t) q (uIoo start L) := by
    rw [uIoo_of_le hL.1]
    exact fun t ht => (ite_eq_left ht.2).symm
  have hz : EqOn (fun _ => (0:ℝ)) q (uIoo L 1) := by
    rw [uIoo_of_le hL.2]
    exact fun t ht => (ite_eq_right ht.1.not_gt).symm
  have hi := ((hf.mono_set (uIcc_subset_uIcc left_mem_uIcc ha)).const_mul w).congr_uIoo he
  have hj : IntervalIntegrable q volume L 1 :=
    intervalIntegrable_const.congr_uIoo hz
  refine ⟨hi.trans hj,?_⟩
  change 0 ≤ ∫ t in start..1, q t
  rw [← intervalIntegral.integral_add_adjacent_intervals hi hj,
      intervalIntegral.integral_congr_uIoo he.symm,intervalIntegral.integral_congr_uIoo hz.symm,
      intervalIntegral.integral_const_mul]
  simpa using mul_nonneg hw hp

theorem checkpoints_nonneg (hi : Inputs X) (ho : Comparisons X opt)
    {cs : List Checkpoint} (hcs : cs ⊆ checkpoints) :
    PositiveIntegral (fun t => dot X opt t (checkpointSum cs t)) := by
  induction cs with
  | nil =>
    simp only [checkpointSum,dot_zero]
    exact ⟨intervalIntegrable_const,by simp⟩
  | cons c cs ih =>
    have hc : c ∈ checkpoints := hcs (by simp)
    obtain ⟨hu,hul,hL⟩ := checkpoint_range hc
    have ha : day c.last ∈ Icc start 1 := ⟨hu.trans hul,hL.trans (by norm_num)⟩
    have hr : day c.last ∈ region := by rwa [region,uIcc_of_le span]
    simp only [checkpointSum,dot_add,dot_checkpoint]
    exact (truncated (hi.ordinary_int opt (day c.switch) hr) ha (ho c hc)
      (by positivity)).add (ih (fun _ hx => hcs (List.mem_cons_of_mem c hx)))

theorem margin_int (opt : ℝ) (h : Regular start 1 coefficients X) :
    FiniteInt (margin start opt coefficients X) := by
  obtain ⟨hg,_⟩ := transfer_zero span h.q h.g
  obtain ⟨hn,_⟩ := transfer_zero span (h.N.sub h.q) h.n
  have hc : FiniteInt (core (effective start 1 coefficients) X) :=
    ((h.ratesInt.add h.excess).add h.residual).add h.price
  rw [funext (split_margin start 1 opt coefficients X)]
  exact (((hc.add (h.z.const_mul X.z)).sub (h.rhs.mul_const opt)).add hg).add hn

theorem interior : ∀ᵐ t ∂window, t ∈ Ioo start 1 := by
  unfold window
  filter_upwards [ae_restrict_mem measurableSet_Icc,
    ae_restrict_of_ae (volume.ae_ne start),ae_restrict_of_ae (volume.ae_ne (1:ℝ))]
    with t ht ha hb
  exact ⟨lt_of_le_of_ne ht.1 ha.symm,lt_of_le_of_ne ht.2 hb⟩

/-- The weighted comparison follows from individual checkpoint and local inequalities.
Only integrability of the profile and weights is needed in this step. -/
theorem combined_margin (hi : Inputs X) (hr : Regular start 1 coefficients X)
    (ho : Comparisons X opt) (hl : ∀ᵐ t ∂window, LocalBounds X opt t) :
    0 ≤ ∫ t in start..1, margin start opt coefficients X t := by
  obtain ⟨hk,hk'⟩ := checkpoints_nonneg hi ho (List.Subset.refl checkpoints)
  obtain ⟨hc,hc'⟩ := hi.corrections_zero opt
  have hm := margin_int opt hr
  have he : 0 ≤ ∫ t in start..1, margin start opt coefficients X t + corrections X opt t := by
    refine hk'.trans (intervalIntegral.integral_mono_ae_restrict span hk (hm.add hc) ?_)
    filter_upwards [hl,interior] with t h ht
    exact pointwise ht h
  rwa [intervalIntegral.integral_add hm hc,hc',add_zero] at he

end
end Secretary.General.Enclosure.Program
