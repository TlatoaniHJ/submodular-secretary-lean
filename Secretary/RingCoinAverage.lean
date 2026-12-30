import Secretary.RingCoinMean

/-! Averaging independent, coordinate-dependent sampling probabilities.
The sampled function may depend on all the other seeds. -/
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

theorem separate_value (i : Fin n) (w : Seed → ℝ)
    {g : Seeds n → ℝ} (hg : ∀ z r, g (Function.update z i r) = g z) :
    (∫ z, w (z i) * g z ∂joint n) =
      (∫ x, w x ∂law) * ∫ z, g z ∂joint n := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => Seed) i).symm
    let g' := fun z : Seeds n => g (e (default,z))
    have h₁ (z : Seed × Seeds n) : e z i = z.1 :=
      Fin.insertNth_apply_same (α := fun _ => Seed) i z.1 z.2
    have h₂ (z : Seed × Seeds n) : g (e z) = g' z.2 := by
      have he : Function.update (e (default,z.2)) i z.1 = e z := Fin.update_insertNth i _ _ _
      rw [← he,hg]
    have hm : MeasurePreserving e (law.prod (joint n)) (joint (n+1)) :=
      (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => law) i).symm
    rw [← hm.integral_comp' (fun z => w (z i) * g z),
      ← hm.integral_comp' g]
    simp only [h₁,h₂]
    rw [integral_prod_mul w g',integral_fun_snd g',probReal_univ,one_smul]

variable {p : Seed → ℝ} {F : Seeds n → Objective n}

theorem coinMean_int (hm : Measurable p) (hp : ∀ z, p z ∈ Icc (0:ℝ) 1)
    (hf : ∀ A, Integrable (fun z => F z A) (joint n)) (l : List (Fin n)) (A : Items n) :
    Integrable (fun z => coinMean l (p ∘ z) (F z) A) (joint n) := by
  induction l generalizing A with
  | nil => exact hf A
  | cons j l ih =>
    have hj : Measurable (fun z : Seeds n => p (z j)) := hm.comp (measurable_pi_apply _)
    refine Integrable.add ((ih A).bdd_mul (c:=1) (measurable_const.sub hj).aestronglyMeasurable ?_)
      ((ih (insert j A)).bdd_mul (c:=1) hj.aestronglyMeasurable ?_)
    · filter_upwards with z
      simp only [Function.comp_apply,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr (hp (z j)).2)]
      exact sub_le_self _ (hp _).1
    filter_upwards with z
    simpa only [Function.comp_apply,Real.norm_eq_abs,abs_of_nonneg (hp (z j)).1] using (hp (z j)).2

theorem coinMean_average (hm : Measurable p) (hp : ∀ z, p z ∈ Icc (0:ℝ) 1)
    (hf : ∀ A, Integrable (fun z => F z A) (joint n))
    {l : List (Fin n)} (hl : l.Nodup) (h : ∀ i ∈ l, ∀ z r, F (Function.update z i r) = F z)
    (A : Items n) :
    (∫ z, coinMean l (p ∘ z) (F z) A ∂joint n) =
      select l (∫ x, p x ∂law) (fun B => ∫ z, F z B ∂joint n) A := by
  induction l generalizing A with
  | nil => rfl
  | cons j l ih =>
    obtain ⟨hj,hl⟩ := List.nodup_cons.mp hl
    have ih' := ih hl (fun i hi => h i (List.mem_cons_of_mem _ hi))
    let g (B : Items n) (z : Seeds n) := coinMean l (p ∘ z) (F z) B
    have hi (B) : Integrable (g B) (joint n) := coinMean_int hm hp hf l B
    have he (B : Items n) (z : Seeds n) (r : Seed) : g B (Function.update z j r) = g B z := by
      unfold g
      rw [h j (by simp)]
      clear * - hj z r F p B
      induction l generalizing B with
      | nil => rfl
      | cons i l ih =>
        simp only [List.mem_cons,not_or] at hj
        simp only [coinMean,Function.comp_apply,Function.update_of_ne (Ne.symm hj.1),ih hj.2]
    have ht (B) : Integrable (fun z => p (z j) * g B z) (joint n) := by
      refine (hi B).bdd_mul (c:=1) (hm.comp (measurable_pi_apply _)).aestronglyMeasurable ?_
      filter_upwards with z
      simpa only [Function.comp_apply,Real.norm_eq_abs,abs_of_nonneg (hp (z j)).1] using (hp (z j)).2
    have hk (z : Seeds n) : coinMean (j :: l) (p ∘ z) (F z) A =
        g A z - p (z j) * g A z + p (z j) * g (insert j A) z := by
      simp only [coinMean,mix,g,Function.comp_apply]
      ring
    simp_rw [hk]
    have hx : Integrable (fun z => g A z - p (z j) * g A z) (joint n) := (hi A).sub (ht A)
    rw [integral_add hx (ht (insert j A))]
    rw [integral_sub (hi A) (ht A),separate_value j p (he A),separate_value j p (he _),select]
    simp only [g,ih',mix]
    ring

end
end Secretary.General.Forecast.Rings
