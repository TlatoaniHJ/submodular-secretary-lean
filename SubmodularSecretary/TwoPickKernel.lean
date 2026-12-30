import SubmodularSecretary.TwoPickData

namespace SubmodularSecretary.GeneralEveryK
open Finset

def rationalSchedule2 : List ℚ := [2825/10000,7224/10000]

/-- Closed finite rational checks against proved, outward interval arithmetic. -/
theorem pKernel2_numeric : ∀ r : Fin 10,
    twoPickP2.getD r 0 ≤ ((pKernelExpression rationalSchedule2 r).enclose 100).lo := by
  native_decide

theorem pKernel2_lower (r : Fin 10) :
    (twoPickP2.getD r 0 : ℝ) ≤ twoPickPKernel [2825/10000,7224/10000] r := by
  have ht : ∀ a ∈ rationalSchedule2, 0 < a := by norm_num [rationalSchedule2]
  have h := pKernelExpression_encloses rationalSchedule2 ht r 100
  have hl : (twoPickP2.getD r 0 : ℝ) ≤
      (((pKernelExpression rationalSchedule2 r).enclose 100).lo : ℝ) := by
    exact_mod_cast pKernel2_numeric r
  have hb := hl.trans h.1
  simpa [rationalSchedule2] using hb

theorem rationalSchedule2_intervals : RationalScheduleIntervals rationalSchedule2 := by
  intro s hs
  simp only [rationalSchedule2, List.length_cons, List.length_nil] at hs
  interval_cases s <;> norm_num [rationalSchedule2]

/-- Closed rational interval computation; the integral identity is proved separately. -/
theorem qKernel2_numeric : ∀ h : Fin 10, ∀ j : Fin 20,
    (twoPickQ2.getD h #[]).getD j 0 ≤
      ((qKernelExpression rationalSchedule2 h j).enclose 100).lo := by
  native_decide

theorem qKernel2_lower (h : Fin 10) (j : Fin 20) :
    ((twoPickQ2.getD h #[]).getD j 0 : ℝ) ≤
      twoPickQKernel [2825/10000,7224/10000] h j := by
  have he := qKernelExpression_encloses rationalSchedule2 rationalSchedule2_intervals h j 100
  have hl : ((twoPickQ2.getD h #[]).getD j 0 : ℝ) ≤
      (((qKernelExpression rationalSchedule2 h j).enclose 100).lo : ℝ) := by
    exact_mod_cast qKernel2_numeric h j
  simpa [rationalSchedule2] using hl.trans he.1

theorem kernel_nonneg : ∀ r : Fin 10, 0 ≤ twoPickP2.getD r 0 ∧
    ∀ j : Fin 20, 0 ≤ (twoPickQ2.getD r #[]).getD j 0 := by
  decide +kernel

/-- Closed finite certificate: all required coefficient lookups find the
correct (r,m,H) entry and that entry satisfies every rational class test. -/
theorem twoPickSelectedClasses_valid :
    ∀ r : Fin 10, ∀ m H : Fin 4,
      (m.val = 2-1 ∨ m.val = 2) → H.val ≤ min r.val m.val →
      let c := classEntry twoPickClasses2 r m H
      c.r = r.val ∧ c.m = m.val ∧ c.H = H.val ∧ c.Valid twoPickQ2 := by
  native_decide

@[simp] theorem realClassMass_cast (q : Array (Array ℚ)) (r ell a : ℕ) :
    realClassMass (fun h j => ((q.getD h #[]).getD j 0 : ℝ)) r ell a =
      (twoPickClassMass q r ell a : ℝ) := by
  simp [realClassMass, twoPickClassMass]

theorem twoPick_class_hypotheses :
    TwoPickClassHypotheses 2
      (fun h j => ((twoPickQ2.getD h #[]).getD j 0 : ℝ))
      (fun r m H => (classAlpha twoPickClasses2 r m H : ℝ))
      (fun r m H => (classBeta twoPickClasses2 r m H : ℝ)) := by
  intro r m hm H hH
  have hmk : m < 4 := by omega
  have hHk : H < 4 := by have := (le_min_iff.mp hH).2; omega
  have hc := twoPickSelectedClasses_valid r ⟨m,hmk⟩ ⟨H,hHk⟩ hm hH
  let c := classEntry twoPickClasses2 r m H
  have hcr : c.r = r.val := hc.1
  have hcm : c.m = m := hc.2.1
  have hcH : c.H = H := hc.2.2.1
  have hvalid : c.Valid twoPickQ2 := hc.2.2.2
  change 0 ≤ (c.alpha : ℝ) ∧ 0 ≤ (c.beta : ℝ) ∧ _
  refine ⟨by exact_mod_cast hvalid.2.2.2.2.1,
    by exact_mod_cast hvalid.2.2.2.2.2.1, ?_, ?_⟩
  · intro d hd hdm a hal hau ell hel heu
    have h := c.test twoPickQ2 hvalid d a ell hd (by simpa [hcm] using hdm)
      (by simpa [hcm, hcH] using hal) (by simpa [hcH] using hau) hel heu
    rw [hcr] at h
    rw [realClassMass_cast]
    change (c.alpha : ℝ)*a + (c.beta : ℝ)*(d-a) ≤ _
    exact_mod_cast h
  · have h := hvalid.2.2.2.2.2.2.2
    rw [hcr,hcm,hcH] at h
    change (c.alpha : ℝ)*H + (c.beta : ℝ)*(m-H) ≤ _
    have hR : ((c.alpha*H + c.beta*(m-H) : ℚ) : ℝ) ≤
        ((∑ j ∈ range 20, (twoPickQ2.getD r #[]).getD j 0 : ℚ) : ℝ) := by
      exact_mod_cast h
    simpa only [Rat.cast_sum, Rat.cast_add, Rat.cast_mul, Rat.cast_sub, Rat.cast_natCast] using hR

end SubmodularSecretary.GeneralEveryK
