import Secretary.RingPosterior

/-! Proportional growth of the visibility of unpurchased labels.
The test can use the other labels visible at the earlier horizon. -/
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

variable (x : Fin n) {w : Items n → Snapshot n → ℝ}

theorem included_gap (hb : ∀ S q, w S q ∈ Icc (0:ℝ) 1)
    {s t : ℝ} (hs : start ≤ s) (hst : s ≤ t) :
    (∫ z, included x (price M f x w s s) t z ∂joint n) -
      (∫ z, included x (price M f x w s s) s z ∂joint n) =
      (horizon t - horizon s) * ∫ z, withoutPrice M f x w s s z ∂joint n := by
  have hi := price_int M f x hb s s
  have hsub : born (horizon s) ⊆ born (horizon t) :=
    fun _ h => le_trans h (horizon_mono hst)
  have he := separate x ((born_meas (horizon t)).diff (born_meas (horizon s)))
    (g:=withoutPrice M f x w s s) (fun z r => by simp [withoutPrice,hide])
  rw [measureReal_sdiff hsub (born_meas _),born_probability (hor_mem hs),
    born_probability (hor_mem (hs.trans hst))] at he
  rw [← integral_sub (included_int x hi t) (included_int x hi s)]
  refine Eq.trans ?_ he
  apply integral_congr_ae
  filter_upwards [fresh] with z hz
  by_cases h : x ∈ shown z s
  · have hn : z x ∉ born (horizon t) \ born (horizon s) :=
      fun hh => hh.2 (shown_mem.mp h)
    simp only [included,h,shown_mono z hst h,↓reduceIte,sub_self,Set.indicator_of_notMem hn,zero_mul]
  by_cases h' : x ∈ shown z t
  · have hm : z x ∈ born (horizon t) \ born (horizon s) :=
      ⟨shown_mem.mp h', fun hh => h (shown_mem.mpr hh)⟩
    simp only [included,h,h',↓reduceIte,sub_zero,Set.indicator_of_mem hm,one_mul]
    rw [price,withoutPrice,← trace_omit M f hz,omit_invisible x h]
  have hn : z x ∉ born (horizon t) \ born (horizon s) :=
    fun hh => h' (shown_mem.mpr hh.1)
  simp only [included,h,h',↓reduceIte,sub_self,Set.indicator_of_notMem hn,zero_mul]

theorem posterior_growth (hb : ∀ S q, w S q ∈ Icc (0:ℝ) 1)
    (hw : ∀ S q, x ∈ q.1.1 → w S q = 0) {s t : ℝ} (hs : start ≤ s) (hst : s ≤ t) :
    horizon t * (∫ z, included x (price M f x w s s) s z ∂joint n) ≤
      horizon s * ∫ z, included x (price M f x w s s) t z ∂joint n := by
  have h := (posterior M f x hb hw le_rfl hs).trans
    (mul_le_mul_of_nonneg_left (price_bound M f x hb hw s s) (hor_mem hs).1)
  linarith only [mul_le_mul_of_nonneg_left h (sub_nonneg.mpr (horizon_mono hst)),
    congrArg (fun a : ℝ => horizon s * a) (included_gap M f x hb hs hst)]

theorem included_later (x : Fin n) {w : Items n → Snapshot n → ℝ}
    (hb : ∀ S q, w S q ∈ Icc (0:ℝ) 1)
    (hw : ∀ S q, x ∈ q.1.1 → w S q = 0) {s t : ℝ} (hs : start ≤ s) (hst : s ≤ t) :
    (∫ z, included x (price M f x w s s) t z ∂joint n) ≤
      horizon t * ∫ z, price M f x w s s z ∂joint n := by
  have h := price_difference M f x hb le_rfl hs
  have hn := sub_nonneg.mpr (hor_mem (hs.trans hst)).2
  linarith only [h,included_gap M f x hb hs hst,
    mul_le_mul_of_nonneg_left (price_bound M f x hb hw s s) hn]

end
end Secretary.General.Forecast.Rings
