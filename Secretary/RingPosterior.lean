import Secretary.RingHistory

/-! A posterior bound for unpurchased labels, tested against the ordered
purchases and the visibility of every other label. -/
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

abbrev Snapshot (n : ℕ) := State n × Diary n

theorem altered_mean (x : Fin n) (s : ℝ) {g : Seeds n → Snapshot n → ℝ}
    (hm : ∀ q, Measurable (fun z => g z q))
    (hb : ∀ z (a : Slot n), g (remove a.1 a.2 z) = g z)
    (hn : ∀ z q, 0 ≤ g z q) :
    (∫ z, g z (trace M f (altered M f x (record s z))) ∂joint n) =
      ∫ z, g z (purchases M f s (hide x z)) ∂joint n := by
  refine (adaptive_integral (reassign_adaptive M f x)
    (g:=fun z l => g z (trace M f (omitLabel x l))) (fun _ => hm _)
    (fun z a => by rw [hb z a]) (fun _ _ => hn _ _) s).trans ?_
  exact integral_congr_ae (fresh.mono fun z hz =>
    congrArg (g z) (trace_omit M f hz s x))

variable (x : Fin n) (w : Items n → Snapshot n → ℝ)

def price (s t : ℝ) (z : Seeds n) := w (shown (hide x z) t) (trace M f (record s z))

def quote (s t : ℝ) (z : Seeds n) :=
  w (shown (hide x z) t) (trace M f (altered M f x (record s z)))

def withoutPrice (s t : ℝ) (z : Seeds n) := w (shown (hide x z) t) (purchases M f s (hide x z))

variable {w}

theorem test_int (hb : ∀ S q, w S q ∈ Icc (0:ℝ) 1) {a : Seeds n → Snapshot n}
    (hm : Measurable a) (t : ℝ) : Integrable (fun z => w (shown (hide x z) t) (a z)) (joint n) := by
  have hu : Measurable (fun z => w (shown (hide x z) t) (a z)) :=
    along (f:=fun z S => w S (a z)) ((shown_meas (t:=fun _ => t) measurable_const).comp
      (hide_meas x)) (fun S => (measurable_of_countable (w S)).comp hm)
  apply Integrable.of_bound hu.aestronglyMeasurable 1
  filter_upwards with z
  rw [Real.norm_of_nonneg (hb _ _).1]
  exact (hb _ _).2

theorem price_int (hb : ∀ S q, w S q ∈ Icc (0:ℝ) 1) (s t : ℝ) :
    Integrable (price M f x w s t) (joint n) :=
  test_int x hb (a:=fun z => trace M f (record s z))
    ((measurable_of_countable (trace M f)).comp (record_meas s)) t

theorem price_bound (hb : ∀ S q, w S q ∈ Icc (0:ℝ) 1)
    (hw : ∀ S q, x ∈ q.1.1 → w S q = 0) (s t : ℝ) :
    (∫ z, price M f x w s t z ∂joint n) ≤ ∫ z, withoutPrice M f x w s t z ∂joint n := by
  trans ∫ z, quote M f x w s t z ∂joint n
  · have hi : Integrable (quote M f x w s t) (joint n) :=
      test_int x hb (a:=fun z => trace M f (altered M f x (record s z)))
        ((measurable_of_countable fun l => trace M f (altered M f x l)).comp (record_meas s)) t
    apply integral_mono (price_int M f x hb s t) hi
    intro z
    change price M f x w s t z ≤ quote M f x w s t z
    unfold price quote
    by_cases hx : x ∈ (runList M f (record s z)).1
    · rw [hw _ _ hx]
      exact (hb _ _).1
    have hg : Growing (record s z) := growing_marks z _ (plan_order s z)
    have he : runList M f (altered M f x (record s z)) = runList M f (record s z) :=
      sync M f hg x hx
    rw [trace,trace,he,sync_history M f hg x hx]
  · refine le_of_eq (altered_mean M f x s (g:=fun z q => w (shown (hide x z) t) q)
      (fun q => (measurable_of_countable (fun S => w S q)).comp
        ((shown_meas (t:=fun _ => t) measurable_const).comp (hide_meas x)))
      ?_ (fun z q => (hb _ q).1))
    intro z a
    have he : shown (remove a.1 a.2 z) t = shown z t := by
      ext i
      rw [shown_mem,shown_mem,remove_birth]
    simp only [shown_hide,he]

theorem price_invisible (w : Items n → Snapshot n → ℝ) {s t : ℝ} (hst : s ≤ t) (ht : start ≤ t) :
    (∫ z, (born (horizon t))ᶜ.indicator (fun _ => (1:ℝ)) (z x) *
      price M f x w s t z ∂joint n) =
      (1 - horizon t) * ∫ z, withoutPrice M f x w s t z ∂joint n := by
  have he := separate x (born_meas (horizon t)).compl (g:=withoutPrice M f x w s t)
    (fun z r => by simp [withoutPrice,hide])
  rw [measureReal_compl (born_meas _),probReal_univ,born_probability (hor_mem ht)] at he
  refine Eq.trans ?_ he
  apply integral_congr_ae
  filter_upwards [fresh] with z hz
  by_cases h : z x ∈ born (horizon t)
  · simp [Set.indicator_of_notMem (show z x ∉ (born (horizon t))ᶜ from fun h' => h' h)]
  have hx : x ∉ shown z s := fun hh => h (shown_mem.mp (shown_mono z hst hh))
  rw [price,withoutPrice,← trace_omit M f hz,omit_invisible x hx]

def included (x : Fin n) (g : Seeds n → ℝ) (t : ℝ) (z : Seeds n) :=
  if x ∈ shown z t then g z else 0

theorem included_int {g : Seeds n → ℝ} (hg : Integrable g (joint n)) (t : ℝ) :
    Integrable (included x g t) (joint n) := by
  have hm : MeasurableSet {z : Seeds n | x ∈ shown z t} :=
    (shown_meas (t:=fun _ => t) measurable_const)
      (Set.to_countable {S : Items n | x ∈ S}).measurableSet
  have he : included x g t = {z : Seeds n | x ∈ shown z t}.indicator g := by
    ext z
    by_cases h : x ∈ shown z t <;> simp [Set.indicator,included,h]
  rw [he]
  exact hg.indicator hm

theorem price_difference (hb : ∀ S q, w S q ∈ Icc (0:ℝ) 1)
    {s t : ℝ} (hst : s ≤ t) (ht : start ≤ t) :
    (∫ z, price M f x w s t z ∂joint n) -
      (∫ z, included x (price M f x w s t) t z ∂joint n) =
      (1 - horizon t) * ∫ z, withoutPrice M f x w s t z ∂joint n := by
  have hi := price_int M f x hb s t
  have he (z : Seeds n) :
      price M f x w s t z - included x (price M f x w s t) t z =
      (born (horizon t))ᶜ.indicator (fun _ => (1:ℝ)) (z x) * price M f x w s t z := by
    by_cases h : x ∈ shown z t
    · have hh : z x ∉ (born (horizon t))ᶜ := fun h' => h' (shown_mem.mp h)
      simp only [included,h,↓reduceIte,Set.indicator_of_notMem hh,zero_mul,sub_self]
    have hh : z x ∈ (born (horizon t))ᶜ := fun h' => h (shown_mem.mpr h')
    simp only [included,h,↓reduceIte,Set.indicator_of_mem hh,one_mul,sub_zero]
  have hh := price_invisible M f x w hst ht
  simp_rw [← he] at hh
  rw [integral_sub hi (included_int x hi t)] at hh
  exact hh

theorem posterior (hb : ∀ S q, w S q ∈ Icc (0:ℝ) 1)
    (hw : ∀ S q, x ∈ q.1.1 → w S q = 0) {s t : ℝ} (hst : s ≤ t) (ht : start ≤ t) :
    (∫ z, included x (price M f x w s t) t z ∂joint n) ≤
      horizon t * ∫ z, price M f x w s t z ∂joint n := by
  have hh := price_difference M f x hb hst ht
  have hn := sub_nonneg.mpr (hor_mem ht).2
  linarith only [hh,mul_le_mul_of_nonneg_left (price_bound M f x hb hw s t) hn]

end
end Secretary.General.Forecast.Rings
