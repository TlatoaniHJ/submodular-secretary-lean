import Secretary.RefinedBounds

/-! Measurability of the first-stop refinement and of both
conditional moments at an arbitrary observation time. -/
open Finset SubmodularSecretary MeasureTheory
namespace Secretary.RankStop
noncomputable section
open Profiles
variable {n k : ℕ}
open Calendar (visible)
open Residual (birthLaw unitBirth)


variable {Ω : Type} [MeasurableSpace Ω]
variable {l : Ω → List Stop} {t : Ω → ℝ} {b : Ω → Fin n → ℝ}
variable {e : Ω → Stop}

theorem hyp_meas {g : Ω → ℕ → ℝ} (hg : ∀ i, Measurable (fun w => g w i))
    (k a c : ℕ) : Measurable (fun w => hyp k a c (g w)) := by
  unfold hyp
  exact (Finset.measurable_fun_sum _ (fun i _ => (hg i).const_mul _)).div_const _

theorem special_meas (k u a v : ℕ) (he : Measurable e) {m : Ω → ℕ} (hm : Measurable m) :
    Measurable (fun w => special k u a v (e w) (m w)) := by
  refine select_nat hm (fun w i => special k u a v (e w) i) ?_
  intro i
  apply Measurable.prodMk
  · apply hyp_meas
    intro j
    exact Measurable.ite ((measurableSet_eq_fun (measurable_const (a := v)) measurable_const).inter
      (measurableSet_le (stop_rank_meas he) measurable_const)) measurable_const
        (remaining_meas he measurable_const)
  · apply Measurable.div_const
    apply hyp_meas
    intro j
    apply Finset.measurable_fun_sum
    intro z _
    have h := stop_time_meas he
    have hg : Measurable (fun w => taken (e w) j z) :=
      (realCast_meas ((stop_rank_meas he).min measurable_const)).div
        (realCast_meas (stop_rank_meas he))
    exact ((measurable_const.mul (h.pow_const z)).mul
      ((measurable_const.sub h).pow_const (v-z))).mul hg

theorem counts_meas (hb : Measurable b) (ht : Measurable t) (he : Measurable e) :
    Measurable (fun w => counts (t w) (b w) (e w).time) :=
  (measurable_of_countable Finset.card).comp (visible_meas hb ((stop_time_meas he).div ht))

theorem proceed_fold (k : ℕ) (g : ℝ → ℕ) (u : List Stop) (s : ℝ × ℝ) :
    proceed k g u s = u.foldl (fun x z => stepPair k z (g z.time) x) s := by
  induction u generalizing s with
  | nil => rfl
  | cons z u ih => rw [proceed,ih]; rfl

theorem special_positions_meas (k u a v : ℕ) (hl : Measurable l) (ht : Measurable t)
    (hb : Measurable b) :
    Measurable (fun w => positions k (special k u a v) (counts (t w) (b w)) (l w)) := by
  let g := fun w => positions k (special k u a v) (counts (t w) (b w))
  refine list_recursion hl g (fun r => Measurable fun w => g w (r w)) measurable_const
    ?_ (fun _ h => h)
  intro z r hz hr _
  simp only [g,positions,proceed_fold]
  refine fold_meas hr (special_meas k u a v hz (counts_meas hb ht hz)) _ ?_
  exact fun _ _ hs he => stepPair_meas k he (counts_meas hb ht he) hs

theorem special_moments_meas (k u a v m : ℕ) (hl : Measurable l) (ht : Measurable t) :
    Measurable (fun w => moments k (special k u a v) (l w) (t w) m) := by
  have hm := special_positions_meas k u a v (hl.comp measurable_fst)
    (ht.comp measurable_fst) (b := (@Prod.snd Ω (Fin m → ℝ))) measurable_snd
  exact (hm.fst.stronglyMeasurable.integral_prod_right' (ν := birthLaw m)).measurable.prodMk
    (hm.snd.stronglyMeasurable.integral_prod_right' (ν := birthLaw m)).measurable


end
end Secretary.RankStop
