import Secretary.StopLocal

/-! Joint measurability of conditional probabilities of purchases. -/
open Finset SubmodularSecretary MeasureTheory
namespace Secretary.RankStop
noncomputable section
open Profiles
variable {n k : ℕ}
open Calendar (visible)
open Residual (birthLaw unitBirth)


variable (f : Objective n) {Ω : Type} [MeasurableSpace Ω]
variable {b : Ω → Fin n → ℝ} {v : Ω → List Stop} {e : Ω → Stop}

theorem options_meas (hb : Measurable b) (he : Measurable e) (r : Purchases n) :
    Measurable (fun ω => options f (visible (b ω)) (e ω) r) :=
  (measurable_of_countable (fun z : Items n × ℕ => live f r.toFinset z.1 z.2)).comp
    ((visible_meas hb (stop_time_meas he)).prodMk (stop_rank_meas he))

theorem idleWeight_meas (hb : Measurable b) (he : Measurable e) (r : Purchases n) :
    Measurable (fun ω => idleWeight f (visible (b ω)) (e ω) r) :=
  (measurable_of_countable (fun z : Items n × ℕ => ((z.2 - z.1.card : ℕ) : ℝ) / z.2)).comp
    ((options_meas f hb he r).prodMk (stop_rank_meas he))

theorem weightAt_meas (hb : Measurable b) (hv : Measurable v) (r u : Purchases n) :
    Measurable (fun ω => weightAt f (visible (b ω)) (v ω) r u) := by
  refine list_recursion hv (fun ω l => weightAt f (visible (b ω)) l r u)
    (fun l => ∀ z : Purchases n, Measurable (fun ω => weightAt f (visible (b ω)) (l ω) z u))
    (fun _ => measurable_const) ?_ (fun _ h => h r)
  intro a l ha _ ih z
  simp only [weightAt_cons]
  refine ((idleWeight_meas f hb ha z).mul (ih z)).add
    (Measurable.div ?_ (realCast_meas (stop_rank_meas ha)))
  let g := fun p : Ω × Items n =>
    ∑ i ∈ p.2, weightAt f (visible (b p.1)) (l p.1) (i :: z) u
  have hg : Measurable g := measurable_from_prod_countable_left (fun S =>
    Finset.measurable_fun_sum S (fun i _ => ih _))
  exact hg.comp (measurable_id.prodMk (options_meas f hb ha z))

end
end Secretary.RankStop
