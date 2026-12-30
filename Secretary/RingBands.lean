import Secretary.RingIntegrated

/-! The height parameter has only finitely many distinct tests, all
empty outside a bounded interval. This also handles the empty ground set. -/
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

abbrev Bands (n : ℕ) := (Items n → Items n) × (Items n → Items n)

def bands (u : ℝ) : Bands n := (exteriors f d u,owners f d u)
def blank : Bands n := (fun _ => ∅,fun _ => ∅)

def ceiling := ∑ A : Items n, ∑ i, gain f A i

theorem ceiling_ge (A : Items n) (i : Fin n) : gain f A i ≤ ceiling f := by
  have hn (B : Items n) (j : Fin n) : 0 ≤ gain f B j := le_max_left _ _
  refine (Finset.single_le_sum (f:=gain f A) (fun j _ => hn A j) (Finset.mem_univ i)).trans ?_
  exact Finset.single_le_sum (f:=fun B => ∑ j, gain f B j)
    (fun B _ => Finset.sum_nonneg fun j _ => hn B j) (Finset.mem_univ A)

theorem bands_meas : Measurable (bands f d) := by
  apply Measurable.prodMk
  · apply Measurable.of_eval
    intro A
    rw [measurable_finset_iff]
    intro i
    simp only [exteriors,Finset.mem_filter,Finset.mem_univ,true_and]
    exact measurableSet_setOfPred.mp measurableSet_Ioc
  apply Measurable.of_eval
  intro A
  rw [measurable_finset_iff]
  intro i
  simp only [owners,Finset.mem_filter,Finset.mem_univ,true_and]
  exact measurableSet_setOfPred.mp measurableSet_Ioc

theorem bands_off (hd : ∀ i, 0 ≤ d i) {u : ℝ} (hu : u ∉ Ioc 0 (ceiling f)) :
    bands f d u = blank := by
  apply Prod.ext
  · funext A
    refine Finset.eq_empty_of_forall_notMem fun i h => ?_
    have hh := (Finset.mem_filter.mp h).2
    exact hu ⟨(hd i).trans_lt hh.1,hh.2.trans (ceiling_ge f A i)⟩
  funext A
  refine Finset.eq_empty_of_forall_notMem fun i h => ?_
  have hh := (Finset.mem_filter.mp h).2
  exact hu ⟨hh.1,hh.2.trans ((min_le_right _ _).trans (ceiling_ge f A i))⟩

theorem band_int (hd : ∀ i, 0 ≤ d i) {g : Bands n → ℝ} (hg : g blank = 0) :
    Integrable (fun u => g (bands f d u)) volume := by
  have hm : Measurable (fun u => g (bands f d u)) :=
    (measurable_of_countable g).comp (bands_meas f d)
  let K := ∑ B, ‖g B‖
  have hi : IntegrableOn (fun _ => K) (Ioc 0 (ceiling f)) volume :=
    integrableOn_const measure_Ioc_lt_top.ne
  refine ((integrable_indicator_iff measurableSet_Ioc).mpr hi).mono' hm.aestronglyMeasurable ?_
  filter_upwards with u
  by_cases hu : u ∈ Ioc 0 (ceiling f)
  · rw [Set.indicator_of_mem hu]
    exact Finset.single_le_sum (f:=fun B => ‖g B‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_univ (bands f d u))
  simp [Set.indicator_of_notMem hu,bands_off f d hd hu,hg]

theorem band_swap (hd : ∀ i, 0 ≤ d i) {g : Bands n → Seeds n → ℝ}
    (hg : ∀ z, g blank z = 0) (hi : ∀ b, Integrable (g b) (joint n)) :
    (∫ u, ∫ z, g (bands f d u) z ∂joint n) =
      ∫ z, ∫ u, g (bands f d u) z ∂volume ∂joint n := by
  let w := fun (b a : Bands n) => if a = b then (if a = blank then (0:ℝ) else 1) else 0
  have hw (b : Bands n) : Integrable (fun u => w b (bands f d u)) volume :=
    band_int f d hd (g:=w b) (by simp [w])
  have he : Function.uncurry (fun u z => g (bands f d u) z) =
      fun x : ℝ × Seeds n => ∑ b, w b (bands f d x.1) * g b x.2 := by
    funext x
    dsimp only [Function.uncurry,w]
    by_cases hb : bands f d x.1 = blank
    · simp [hb,hg]
    simp [hb,ite_mul]
  apply integral_integral_swap
  rw [he]
  exact integrable_finsetSum _ fun b _ => (hw b).mul_prod (hi b)

end
end Secretary.General.Forecast.Rings
