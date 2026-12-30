import Secretary.LateMarks

/-! For a fixed schedule the deleted test has the same mean per unit
of birth time on both intervals. Its two contributions cancel. -/
open Finset MeasureTheory SubmodularSecretary
namespace Secretary.Master.Late
open Payments Payments.Track Calendar Arrival Residual Coupling Probe Virtual
noncomputable section
variable {n : ℕ} (M : Constraint n) (f : Objective n) (O : List (Fin n)) (z : ℝ)
variable (t s : ℝ) (l : List ℝ)

theorem integrable_hit (a : ℝ) (x : Fin n) :
    Integrable (fun b => if b x ≤ a then test M f O z t l x b else 0) (birthLaw n) :=
  (test_integrable M f O z t l x).indicator (measurableSet_le (measurable_pi_apply x)
    measurable_const)

theorem integrable_mass (a : ℝ) : Integrable (mass M f O z t l a) (birthLaw n) :=
  (integrable_finsetSum univ fun x _ => integrable_hit M f O z t l a x).div_const _

theorem mass_mean (a : ℝ) (ha : a ∈ Set.Icc (0:ℝ) 1) :
    (∫ b, mass M f O z t l a b ∂birthLaw n) =
      a * ((∑ x, ∫ b, test M f O z t l x b ∂birthLaw n) / (Fintype.card (Marks n l) : ℝ)) := by
  unfold mass
  rw [integral_div,integral_finsetSum _ (fun x _ => integrable_hit M f O z t l a x)]
  simp only [fun x => separate x (test M f O z t l x) a ha (test_update M f O z t l x),
    ← mul_sum,mul_div_assoc]

theorem schedule_bound (hm : MonotoneObjective f) (hf : Submodular f)
    (ho : l.Pairwise (· ≤ ·)) (hl : ∀ v ∈ l, v ≤ s)
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) :
    s * read M f (lift (get M f O z (q M))) t s l ≤
      t * read M f (earlyRank M f O z) t s l + (t-s) * read M f (buyers M f O z) t s l := by
  have ha := (integrable_avg M f (lift (get M f O z (q M))) t s l).const_mul s
  have hb := (integrable_avg M f (earlyRank M f O z) t s l).const_mul t
  have hc := (integrable_avg M f (buyers M f O z) t s l).const_mul (t-s)
  have hms := (integrable_mass M f O z t l s).const_mul t
  have hmt := (integrable_mass M f O z t l t).const_mul s
  have h := integral_mono (ha.add hms) ((hb.add hc).add hmt)
    (calendar_bound M f O z t s l hm hf ho hl hs hst)
  simp only [Pi.add_apply] at h
  rw [integral_add ha hms] at h
  have hbc := hb.add hc
  simp only [Pi.add_def] at hbc
  rw [integral_add hbc hmt,integral_add hb hc] at h
  simp only [integral_const_mul,mass_mean M f O z t l s ⟨hs,hst.trans ht⟩,
    mass_mean M f O z t l t ⟨hs.trans hst,ht⟩] at h
  unfold Probe.read
  linarith only [h]

end
end Secretary.Master.Late
