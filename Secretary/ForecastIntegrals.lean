import Secretary.ForecastBalance

/-! Continuity through the freeze and the forecast switches. -/
open Set MeasureTheory
namespace Secretary.General.Enclosure.Program
open Combination Forecast
noncomputable section

abbrev region := uIcc start 1

theorem member {t : ℝ} (h : t ∈ region) : t ∈ Icc start 1 := by
  rwa [region,uIcc_of_le span] at h

theorem factor_cont : Continuous factor := by
  unfold factor
  refine Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const ?_
  intro x hx
  simp [hx]

theorem factor_gt {t : ℝ} (h : start ≤ t) : 0 < factor t := by
  have hs := start_lt.1
  have ht := hs.trans_le h
  have hf := hs.trans start_lt.2.1
  unfold factor
  split <;> positivity

theorem horizon_cont : Continuous horizon := continuous_id.min continuous_const

theorem inv_cont : ContinuousOn invFactor region :=
  factor_cont.continuousOn.inv₀ fun _ ht => (factor_gt (member ht).1).ne'

theorem speed_cont : ContinuousOn speed region :=
  horizon_cont.continuousOn.inv₀ fun _ ht =>
    (start_lt.1.trans_le (hor_range (member ht).1).1).ne'

theorem prob_cont : ContinuousOn prob region := by
  change ContinuousOn ((Iic freeze).piecewise earlyProb lateProb) region
  apply ContinuousOn.piecewise
  · rintro x ⟨_,hx⟩
    rw [frontier_Iic,mem_singleton_iff] at hx
    exact hx.symm ▸ switch_join
  · unfold earlyProb
    have hn : ∀ x ∈ region ∩ closure (Iic freeze), x ≠ (0:ℝ) :=
      fun x hx => (start_lt.1.trans_le (member hx.1).1).ne'
    exact (continuousOn_id.sub (continuousOn_const.div continuousOn_id hn)).div_const _
  · exact (show Continuous lateProb by unfold lateProb; fun_prop).continuousOn

theorem switch_range (i : Kind) : start < day i.switch ∧ day i.switch ≤ 1 := by
  cases i <;> norm_num [day,Kind.switch,start]

theorem lambda_cont (u : ℝ) : ContinuousOn (lambdaBar u) region :=
  continuousOn_const.add ((prob_cont.mul factor_cont.continuousOn).div_const _)

theorem lambda_gt {u t : ℝ} (hu : start < u) (ht : start ≤ t) : 0 < lambdaBar u t :=
  add_pos_of_pos_of_nonneg (sub_pos.mpr (prob_range hu).2)
    (div_nonneg (mul_nonneg (prob_mem ht).1 (factor_gt ht).le) (factor_gt hu.le).le)

theorem growth_cont (i : Kind) : Continuous (growth i) := by
  unfold growth
  refine Continuous.if_le (factor_cont.mul ((continuous_const.sub continuous_id).rexp))
    factor_cont continuous_const continuous_id ?_
  intro x hx
  simp [hx]

theorem growth_gt (i : Kind) {t : ℝ} (ht : start ≤ t) : 0 < growth i t := by
  have h := factor_gt ht
  unfold growth
  split <;> positivity

theorem rho_int (bs : List Band) (e : Band → Ends) :
    IntervalIntegrable (rho bs e) volume start 1 := by
  apply grid_int
  intro k _ _
  let v := lookup bs k
  have hc : Continuous (interpolate v (e v)) := by unfold interpolate; fun_prop
  apply (hc.intervalIntegrable _ _).congr_uIoo
  rw [uIoo_of_le (edge_le _)]
  intro t ht
  simp only [rho,index_eq ht,v]

theorem integrand_int (i : Kind) : IntervalIntegrable (integrand bands i) volume start 1 := by
  unfold integrand
  simp only [div_eq_mul_inv]
  exact (rho_int _ _).mul_continuousOn
    ((growth_cont i).continuousOn.inv₀ fun _ ht => (growth_gt i (member ht).1).ne')

abbrev FiniteInt (f : ℝ → ℝ) := IntervalIntegrable f volume start 1

structure Inputs (X : Profile) : Prop where
  g : FiniteInt X.g
  n : FiniteInt X.n
  v : FiniteInt X.v
  phi : FiniteInt X.phi
  j : FiniteInt X.j

variable {X : Profile} {opt : ℝ} {f g : ℝ → ℝ}

theorem cum_cont (hf : FiniteInt f) : ContinuousOn (cum start f) region :=
  intervalIntegral.continuousOn_primitive_interval' hf left_mem_uIcc

theorem int_choose {P : ℝ → Prop} [d : DecidablePred P] (hp : MeasurableSet {t | P t})
    (hf : FiniteInt f) (hg : FiniteInt g) : FiniteInt (fun t => if P t then f t else g t) := by
  unfold FiniteInt at *
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le span] at *
  let _ : DecidablePred (fun t => t ∈ {x | P x}) := d
  exact Integrable.piecewise (s:={x | P x}) hp (Integrable.integrableOn hf) (Integrable.integrableOn hg)

theorem Inputs.potential_int (h : Inputs X) (opt : ℝ) : FiniteInt (potential X opt) :=
  h.v.add (((continuousOn_const.sub prob_cont).intervalIntegrable).mul_const opt)

theorem Inputs.loss_int (h : Inputs X) : FiniteInt (loss X) :=
  (h.n.add h.g).add ((speed_cont.sub continuousOn_const).mul
    ((cum_cont h.g).sub (cum_cont h.n))).intervalIntegrable

theorem Inputs.theta_int (h : Inputs X) (opt u : ℝ) : FiniteInt (theta X opt u) := by
  have hc := ((cum_cont h.n).intervalIntegrable.add h.j).continuousOn_mul
    (speed_cont.sub (continuousOn_const (c:=(1:ℝ))))
  exact ((((h.potential_int opt).add hc).add h.n).continuousOn_mul
    (factor_cont.continuousOn.div_const (factor u))).sub h.n

theorem Inputs.charge_int (h : Inputs X) (opt : ℝ) (i : Kind) :
    FiniteInt (charge X opt i) := by
  let u := day i.switch
  have hn : FiniteInt (fun t => X.n t / lambdaBar u t) := by
    simp only [div_eq_mul_inv]
    exact h.n.mul_continuousOn ((lambda_cont u).inv₀ fun _ ht =>
      (lambda_gt (switch_range i).1 (member ht).1).ne')
  have hl := int_choose (P:=fun t => u ≤ t) measurableSet_Ici h.loss_int hn
  have hs := int_choose (P:=fun t => u ≤ t) measurableSet_Ici h.loss_int
    (hn.add (((h.theta_int opt u).mul_continuousOn inv_cont).mul_const ((1-prob u)⁻¹)))
  cases i with
  | ordered => exact (h.n.add (h.potential_int opt)).add (h.phi.continuousOn_mul speed_cont)
  | thinned => exact hl
  | sample650 | sample750 => exact hs

theorem Inputs.driver_int (h : Inputs X) (opt : ℝ) (i : Kind) :
    FiniteInt (driver X opt i) :=
  (h.charge_int opt i).continuousOn_mul (growth_cont i).continuousOn

def Cancels (w : ℝ → ℝ) := FiniteInt w ∧ (∫ t in start..1, w t) = 0

theorem Cancels.add (hf : Cancels f) (hg : Cancels g) :
    Cancels (fun t => f t + g t) :=
  ⟨hf.1.add hg.1,by rw [intervalIntegral.integral_add hf.1 hg.1,hf.2,hg.2,zero_add]⟩

theorem Inputs.cancels (h : Inputs X) (opt : ℝ) (i : Kind) :
    Cancels (correction X opt i) :=
  transfer_zero span (integrand_int i) (h.driver_int opt i)

theorem Inputs.corrections_zero (h : Inputs X) (opt : ℝ) :
    Cancels (corrections X opt) :=
  (((h.cancels opt .ordered).add (h.cancels opt .thinned)).add
    (h.cancels opt .sample650)).add (h.cancels opt .sample750)

end
end Secretary.General.Enclosure.Program
