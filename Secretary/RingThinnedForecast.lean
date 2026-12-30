import Secretary.RingBeforeSwitch

/-! The thinned forecast holds for the actual process. For the two
sample forecasts only the preload estimate is needed. -/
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

variable {f} {O : Items n} {d : Fin n → ℝ}

theorem replay_switch (hn : Normalized f) (hp : Nonnegative f) (hf : Submodular f)
    (hd : Caps f O d) (ho : Best M f O) (i : Kind) :
    ∀ᵐ t ∂window, day i.switch ≤ t →
      SwitchRow (profile M f O d) i t (thinMean M f O d (day i.switch) t start)
        (pinRate M f O d (day i.switch) t) := by
  have hu := switch_range i
  have h₀ : freeze ≤ day i.switch := by cases i <;> norm_num [freeze,day,Kind.switch]
  filter_upwards [interior,thin_diagonal M hn hf hd hu.1.le] with t ht hx
  intro h
  exact thin_switch M hn hp hf hd ho h ht.2.le (pinRate_int M hf hd hu.2 t)
    (before_switch M hf hd hu h) (after_switch M hn hp hf hd ho h₀ ht.2.le) hx

theorem thinned_forecast (hn : Normalized f) (hp : Nonnegative f) (hf : Submodular f)
    (hd : Caps f O d) (ho : Best M f O) :
    ∀ᵐ t ∂window, switchTime ≤ t → thinnedForecast (profile M f O d) (f O) t := by
  have hu := switch_range .thinned
  have e : day Kind.thinned.switch = switchTime := by norm_num [day,Kind.switch,switchTime]
  filter_upwards [interior,replay_switch M hn hp hf hd ho .thinned] with t ht hx
  intro h
  have he : day Kind.thinned.switch ≤ t := e.symm ▸ h
  refine thin_of_switch he (inputs M hn hp hf hd ho) (pinRate_int M hf hd hu.2 t)
    (pinRate_le M hn hf hd hu.2 t) (hx he) ?_
  rw [e]
  exact start_thin_lower M hn hp hf hd ho.1 ⟨h,ht.2.le⟩

def PreloadAt (M : Constraint n) (f : Objective n) (O : Items n) (d : Fin n → ℝ) (u : ℝ) :=
  ∀ᵐ t ∂window, u ≤ t →
    preload (profile M f O d) (f O) u (sampleMean M f O d u t start) (pinRate M f O d u t)

theorem sample_of_preload (hn : Normalized f) (hp : Nonnegative f) (hf : Submodular f)
    (hd : Caps f O d) (ho : Best M f O) (i : Kind) (h : PreloadAt M f O d (day i.switch)) :
    ∀ᵐ t ∂window, day i.switch ≤ t → sampleForecast (profile M f O d) (f O) i t := by
  have hu := switch_range i
  filter_upwards [interior,replay_switch M hn hp hf hd ho i,h] with t ht hx hy
  intro h'
  exact sample_of_switch h' (inputs M hn hp hf hd ho) (pinRate_int M hf hd hu.2 t)
    (pinRate_le M hn hf hd hu.2 t) (hx h') (hy h')
    (start_sample_lower M hn hp hf hd ho.1 ⟨hu.1.le,hu.2⟩ (Ioo_subset_Icc_self ht))

theorem estimates_of_preload (hn : Normalized f) (hp : Nonnegative f) (hf : Submodular f)
    (hd : Caps f O d) (ho : Best M f O)
    (h₆₅ : PreloadAt M f O d freeze) (h₇₅ : PreloadAt M f O d (3/4)) :
    Estimates M f O d := by
  apply estimates_of_thinning M hn hp hf hd ho (thinned_forecast M hn hp hf hd ho)
  · rw [show freeze = day Kind.sample650.switch by norm_num [freeze,day,Kind.switch]] at h₆₅ ⊢
    exact sample_of_preload M hn hp hf hd ho _ h₆₅
  rw [show (3:ℝ)/4 = day Kind.sample750.switch by norm_num [day,Kind.switch]] at h₇₅ ⊢
  exact sample_of_preload M hn hp hf hd ho _ h₇₅

end
end Secretary.General.Forecast.Rings
