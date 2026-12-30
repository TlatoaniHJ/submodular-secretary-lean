import Secretary.RingThinRegular

/-! Application of the extension estimates to the three switches.
The remaining hypotheses concern changes of the thinned process. -/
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

variable (O : Items n) (d : Fin n → ℝ)

def BeforeSwitch (u t : ℝ) (b : ℝ → ℝ) :=
  ∀ s ∈ Icc start u, thinMean M f O d u t s ≤ thinMean M f O d u t u +
    (∫ y in s..u, speed y * thinMean M f O d u t y) + ∫ y in s..u, b y / lambdaBar u y

def AfterSwitch (u t : ℝ) :=
  ∀ s ∈ Icc u t, thinMean M f O d u t s ≤ thinMean M f O d u t t +
    ∫ y in s..t, ((speed y - 1) * thinMean M f O d u t y +
      (deriv (N M f d) y + deriv (G M f) y))

variable {f O d} {i : Kind} {u t : ℝ} {b : ℝ → ℝ}

theorem thin_switch (hn : Normalized f) (hp : Nonnegative f) (hf : Submodular f)
    (hd : Caps f O d) (ho : Best M f O) (hu : day i.switch ≤ t) (ht : t ≤ 1)
    (hb : FiniteInt b) (h₁ : BeforeSwitch M f O d (day i.switch) t b)
    (h₂ : AfterSwitch M f O d (day i.switch) t)
    (hx : thinMean M f O d (day i.switch) t t ≤ deriv (G M f) t) :
    SwitchRow (profile M f O d) i t (thinMean M f O d (day i.switch) t start) b := by
  have hfz : freeze ≤ day i.switch := by cases i <;> norm_num [day,Kind.switch,freeze]
  refine switchRow_of_intervals hu ht (inputs M hn hp hf hd ho)
    (thinMean_int M hf hd (switch_range i).1.le t) hb hx h₁ ?_
  intro s hs
  refine (h₂ s hs).trans_eq (congrArg (_ + ·) (intervalIntegral.integral_congr ?_))
  rw [uIcc_of_le hs.2]
  intro y hy
  simp only [switchDelta,profile,speed,horizon,min_eq_right (hfz.trans hu),
    min_eq_right ((hfz.trans hs.1).trans hy.1),sub_self,zero_mul,add_zero]

/-- The loss rate must simultaneously cover pre-switch losses, be
dominated by the exterior purchase rate and satisfy the preload bound
at either sample switch. -/
def ThinChanges (M : Constraint n) (f : Objective n) (O : Items n) (d : Fin n → ℝ) (i : Kind) :=
  let u := day i.switch
  ∀ᵐ t ∂window, u ≤ t → AfterSwitch M f O d u t ∧
    ∃ b : ℝ → ℝ, FiniteInt b ∧ (b ≤ᵐ[volume.restrict (Icc start u)] deriv (N M f d)) ∧
      BeforeSwitch M f O d u t b ∧
      (i ≠ .thinned → preload (profile M f O d) (f O) u (sampleMean M f O d u t start) b)

theorem estimates_of_changes (hn : Normalized f) (hp : Nonnegative f) (hf : Submodular f)
    (hd : Caps f O d) (ho : Best M f O)
    (h : ∀ i : Kind, i ≠ .ordered → ThinChanges M f O d i) :
    Estimates M f O d := by
  have hi := inputs M hn hp hf hd ho
  have hsample (i : Kind) (hne : i ≠ .ordered) (hni : i ≠ .thinned) :
      ∀ᵐ t ∂window, day i.switch ≤ t → sampleForecast (profile M f O d) (f O) i t := by
    have hu := switch_range i
    filter_upwards [interior,thin_diagonal M hn hf hd hu.1.le,h i hne] with t ht hx hy
    intro hu'
    obtain ⟨h₂,b,hb,he,h₁,hp'⟩ := hy hu'
    exact sample_of_switch hu' hi hb he (thin_switch M hn hp hf hd ho hu' ht.2.le hb h₁ h₂ hx)
      (hp' hni) (start_sample_lower M hn hp hf hd ho.1 ⟨hu.1.le,hu.2⟩ (Ioo_subset_Icc_self ht))
  apply estimates_of_thinning M hn hp hf hd ho
  · have e : day Kind.thinned.switch = switchTime := by norm_num [day,Kind.switch,switchTime]
    filter_upwards [interior,thin_diagonal M hn hf hd (switch_range .thinned).1.le,
      h .thinned (by decide)] with t ht hx hy
    intro ht'
    have hu : day Kind.thinned.switch ≤ t := e.symm ▸ ht'
    obtain ⟨h₂,b,hb,he,h₁,_⟩ := hy hu
    refine thin_of_switch hu hi hb he (thin_switch M hn hp hf hd ho hu ht.2.le hb h₁ h₂ hx) ?_
    rw [e]
    exact start_thin_lower M hn hp hf hd ho.1 ⟨ht',ht.2.le⟩
  · rw [show freeze = day Kind.sample650.switch by norm_num [freeze,day,Kind.switch]]
    exact hsample _ (by decide) (by decide)
  rw [show (3:ℝ)/4 = day Kind.sample750.switch by norm_num [day,Kind.switch]]
  exact hsample _ (by decide) (by decide)

end
end Secretary.General.Forecast.Rings
