import Secretary.ClockLabels

/-! Joint measurability under random births, random rings and random
observation times. Conditional on the number of rings a finite array of
comparisons suffices, including at ties. -/
open MeasureTheory SubmodularSecretary
namespace Secretary.Master
open Calendar Arrival Residual
noncomputable section
variable {n m : ℕ} (M : Constraint n) (f : Objective n) (X : Items n) (V z : ℝ)

def view (s : ℝ) (u : Fin m → ℝ) (b : Fin n → ℝ) :=
  ( (fun ij : Fin m × Fin m => decide (time (u ij.1) ≤ time (u ij.2))),
    (fun i => decide (time (u i) ≤ s)),
    (fun ji : Fin n × Fin m => decide (b ji.1 ≤ time (u ji.2))),
    (fun j => decide (b j ≤ s)) )

theorem view_data {s t : ℝ} {u v : Fin m → ℝ} {b c : Fin n → ℝ}
    (h : view s u b = view t v c) :
    visible b s = visible c t ∧
    (∀ i, visible b (time (u i)) = visible c (time (v i))) ∧
    ∃ I : List (Fin m),
      rings (schedule u) s = I.map (fun i => time (u i)) ∧
      rings (schedule v) t = I.map (fun i => time (v i)) := by
  simp only [view,Prod.mk.injEq] at h
  obtain ⟨ho,hl,hb,hs⟩ := h
  have he : order u = order v := by
    have hcmp : (fun i j => decide (time (u i) ≤ time (u j))) =
        (fun i j => decide (time (v i) ≤ time (v j))) :=
      funext fun i => funext fun j => congrFun ho (i,j)
    rw [order,order,hcmp]
  have ht : visible b s = visible c t := by
    ext i
    simpa using congrFun hs i
  have hi (i : Fin m) : visible b (time (u i)) = visible c (time (v i)) := by
    ext j
    simpa using congrFun hb (j,i)
  refine ⟨ht,hi,(order v).filter (fun i => decide (time (v i) ≤ t)),?_⟩
  simp only [rings,schedule,List.filter_map,Function.comp_def,he,hl,and_self]

theorem view_congr {s t : ℝ} {u v : Fin m → ℝ} {b c : Fin n → ℝ}
    (h : view s u b = view t v c) :
    score M f X V z s (rings (schedule u) s) b =
      score M f X V z t (rings (schedule v) t) c := by
  obtain ⟨ht,hi,I,h₁,h₂⟩ := view_data h
  rw [h₁,h₂]
  exact score_congr M f X V z s t _ _ b c ht hi _

variable {Ω : Type} [MeasurableSpace Ω]
variable {s : Ω → ℝ} {u : Ω → Fin m → ℝ} {b : Ω → Fin n → ℝ}

theorem measurable_view (hs : Measurable s) (hu : Measurable u) (hb : Measurable b) :
    Measurable (fun ω => view (s ω) (u ω) (b ω)) := by
  have ht (i : Fin m) : Measurable (fun ω => time (u ω i)) :=
    (((measurable_pi_apply i).comp hu).sub_const _).exp
  have hx (j : Fin n) : Measurable (fun ω => b ω j) := (measurable_pi_apply j).comp hb
  exact (Measurable.of_eval fun ij : Fin m × Fin m => measurable_decision (measurableSet_le (ht ij.1)
    (ht ij.2))).prodMk ((Measurable.of_eval fun i => measurable_decision
      (measurableSet_le (ht i) hs)).prodMk ((Measurable.of_eval fun ji : Fin n × Fin m => measurable_decision
        (measurableSet_le (hx ji.1) (ht ji.2))).prodMk (Measurable.of_eval fun j =>
          measurable_decision (measurableSet_le (hx j) hs))))

theorem measurable_score (hs : Measurable s) (hu : Measurable u) (hb : Measurable b) :
    Measurable (fun ω => score M f X V z (s ω) (rings (schedule (u ω)) (s ω)) (b ω)) := by
  let q := fun ω => view (s ω) (u ω) (b ω)
  let g := fun ω => score M f X V z (s ω) (rings (schedule (u ω)) (s ω)) (b ω)
  have hg : g.FactorsThrough q := fun _ _ h => view_congr M f X V z h
  let G := Function.extend q g (fun _ => 0)
  have he : (fun ω => G (q ω)) = g := funext (hg.extend_apply _)
  change Measurable g
  rw [← he]
  exact
    (measurable_of_countable G).comp (measurable_view hs hu hb)

theorem integrable_potential (s : ℝ) (m : ℕ) :
    Integrable (fun u => potential M f X V z s (rings (schedule u) s)) (birthLaw m) := by
  let g := fun p : (Fin n → ℝ) × (Fin m → ℝ) =>
    score M f X V z s (rings (schedule p.2) s) p.1
  have hm : Measurable g := measurable_score M f X V z measurable_const
    measurable_snd measurable_fst
  have hg : Integrable g ((birthLaw n).prod (birthLaw m)) := by
    apply (integrable_const (2*(n:ℝ))).mono' hm.aestronglyMeasurable
    apply Filter.Eventually.of_forall
    intro p
    have hb := score_bounds M f X V z s (rings (schedule p.2) s) p.1
    exact (Real.norm_of_nonneg hb.1).le.trans hb.2
  simpa only [g,score_mean] using hg.integral_prod_right

end
end Secretary.Master
