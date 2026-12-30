import Secretary.VisibleClock

/-! Product law of births and clocks. The two parts of the sample in H
are observations on disjoint sets of coordinates. -/
open Set MeasureTheory ProbabilityTheory
open scoped NNReal
namespace Secretary.General.Forecast.Rings
open Combination Enclosure.Program
noncomputable section

open _root_.Secretary.Residual SubmodularSecretary

abbrev Seed := ℝ × Clock

def law := unitBirth.prod clockLaw

instance : IsProbabilityMeasure law := by unfold law; infer_instance

def quiet (s u : ℝ) := {z : Seed | z.2 ∈ avoids (active z.1 s u)}

theorem quiet_meas (s u : ℝ) : MeasurableSet (quiet s u) := by
  change MeasurableSet {z : Seed | ∀ j, j < z.2.1 → z.2.2 j ∉ active z.1 s u}
  rw [ofPred_forall]
  refine MeasurableSet.iInter fun j =>
    (measurableSet_lt measurable_const measurable_snd.fst).imp ?_
  have hm : Measurable (fun z : Seed => z.2.2 j) := measurable_snd.snd.eval
  exact ((measurableSet_le measurable_fst (horizon_meas.comp hm)).inter
    (measurableSet_Ioc.preimage hm)).compl

variable {s u y : ℝ}

theorem quiet_probability (hs : start ≤ s) (hsu : s ≤ u) (hu : u ≤ 1) :
    law.real (quiet s u) = lambdaBar u s := by
  have he (b : ℝ) : clockLaw (Prod.mk b ⁻¹' quiet s u) = ENNReal.ofReal (survival s u b) := by
    rw [← no_visible_ring b hs hsu hu,Measure.real,ENNReal.ofReal_toReal (measure_ne_top _ _)]
    rfl
  rw [Measure.real,law,Measure.prod_apply (quiet_meas s u)]
  simp only [he]
  rw [← survival_integral hs hsu hu,intervalIntegral.integral_of_le zero_le_one,
    ← integral_Icc_eq_integral_Ioc,integral_eq_lintegral_of_nonneg_ae _
      (survival_mono hs hsu hu).measurable.aestronglyMeasurable]
  · rfl
  · exact Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le

theorem visible_probability (hu : start ≤ u) (hu' : u ≤ 1) :
    law.real (quiet start u)ᶜ = prob u := by
  rw [measureReal_compl (quiet_meas _ _),probReal_univ,quiet_probability le_rfl hu hu',
    lambdaBar,prob_start]
  ring

def born (y : ℝ) := {z : Seed | z.1 ≤ y}

theorem born_meas (y : ℝ) : MeasurableSet (born y) :=
  measurableSet_le measurable_fst measurable_const

theorem born_probability (hy : y ∈ Icc (0:ℝ) 1) : law.real (born y) = y := by
  have h : born y = Iic y ×ˢ univ := by ext; simp [born]
  rw [law,h]
  rw [Measure.real,Measure.prod_prod,measure_univ,mul_one]
  have he : Iic y ∩ Icc (0:ℝ) 1 = Icc 0 y := by
    ext t
    simp only [mem_inter_iff,mem_Iic,mem_Icc]
    exact ⟨fun h => ⟨h.2.1,h.1⟩,fun h => ⟨h.2,h.1,h.2.trans hy.2⟩⟩
  rw [unitBirth,Measure.restrict_apply measurableSet_Iic,he]
  simp [hy.1]

variable {n : ℕ}

abbrev Seeds (n : ℕ) := Fin n → Seed

def joint (n : ℕ) := Measure.pi (fun _ : Fin n => law)

instance (n : ℕ) : IsProbabilityMeasure (joint n) := by unfold joint; infer_instance

theorem separate (i : Fin n) {S : Set Seed} (hS : MeasurableSet S)
    {g : Seeds n → ℝ} (hg : ∀ z r, g (Function.update z i r) = g z) :
    (∫ z, S.indicator (fun _ => (1:ℝ)) (z i) * g z ∂joint n) =
      law.real S * ∫ z, g z ∂joint n := by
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
    rw [← hm.integral_comp' (fun z => S.indicator (fun _ => (1:ℝ)) (z i) * g z),
      ← hm.integral_comp' g]
    simp only [h₁,h₂]
    rw [integral_prod_mul (S.indicator (fun _ => (1:ℝ))) g',integral_indicator_const _ hS,
      smul_eq_mul,mul_one,integral_fun_snd g',probReal_univ,one_smul]

theorem finite_int {α : Type} [MeasurableSpace α] [MeasurableSingletonClass α] [Finite α]
    (f : α → ℝ) {a : Seeds n → α} (ha : Measurable a) :
    Integrable (fun z => f (a z)) (joint n) := by
  obtain ⟨B,hB⟩ := (Set.finite_range fun x => ‖f x‖).bddAbove
  exact Integrable.of_bound ((measurable_of_countable f).comp ha).aestronglyMeasurable B
    (Filter.Eventually.of_forall fun z => hB (mem_range_self (a z)))

open Finset
open scoped Classical

def observe (E : Fin n → Set Seed) (J A : Items n) (z : Seeds n) :=
  A ∪ J.filter (fun i => z i ∈ E i)

variable {E : Fin n → Set Seed} {i : Fin n} {J : Items n}

theorem observe_meas (hE : ∀ i, MeasurableSet (E i)) (J A : Items n) :
    Measurable (observe E J A) := by
  rw [measurable_finset_iff]
  intro i
  simp only [observe,Finset.mem_union,Finset.mem_filter]
  have hm : Measurable (fun z : Seeds n => z i ∈ E i) := by
    rw [← measurableSet_setOfPred]
    exact (hE i).preimage (show Measurable (fun z : Seeds n => z i) from measurable_pi_apply i)
  exact measurable_const.or (measurable_const.and hm)

theorem observe_update (E : Fin n → Set Seed) (hi : i ∉ J) (A : Items n)
    (z : Seeds n) (r : Seed) :
    observe E J A (Function.update z i r) = observe E J A z := by
  unfold observe
  congr 1
  exact filter_congr fun j hj => by
    rw [Function.update_of_ne (show j ≠ i by rintro rfl; contradiction)]

theorem observe_step (hE : ∀ i, MeasurableSet (E i)) (hi : i ∉ J)
    (A : Items n) (F : Objective n) :
    (∫ z, F (observe E (insert i J) A z) ∂joint n) =
      mix (law.real (E i)) (∫ z, F (observe E J A z) ∂joint n)
        (∫ z, F (observe E J (insert i A) z) ∂joint n) := by
  let g := fun B z => F (observe E J B z)
  have hg (B : Items n) : Integrable (g B) (joint n) := finite_int F (observe_meas hE J B)
  let e := fun (S : Set Seed) (z : Seeds n) => S.indicator (fun _ => (1:ℝ)) (z i)
  have he (B : Items n) (S : Set Seed) (hS : MeasurableSet S) :
      Integrable (fun z => e S z * g B z) (joint n) := by
    have hm : Measurable (fun z : Seeds n => z i) := measurable_pi_apply i
    apply ((hg B).indicator (hS.preimage hm)).congr
    filter_upwards with z
    simp [e,Set.indicator,ite_mul]
  have hs (B : Items n) (S : Set Seed) (hS : MeasurableSet S) :
      (∫ z, e S z * g B z ∂joint n) = law.real S * ∫ z, g B z ∂joint n :=
    separate i hS (fun z r => congrArg F (observe_update E hi B z r))
  have hw (z : Seeds n) : F (observe E (insert i J) A z) =
      e (E i)ᶜ z * g A z + e (E i) z * g (insert i A) z := by
    by_cases ha : z i ∈ E i <;> simp [observe,filter_insert,e,g,ha,Set.indicator]
  simp only [hw]
  rw [integral_add (he A _ (hE i).compl) (he _ _ (hE i)),hs _ _ (hE i).compl,
    hs _ _ (hE i),measureReal_compl (hE i),probReal_univ]
  rfl

theorem observe_list (hE : ∀ i, MeasurableSet (E i)) (F : Objective n)
    {L : List (Fin n)} (hl : L.Nodup) {p : ℝ}
    (hp : ∀ i ∈ L, law.real (E i) = p) (hj : ∀ i ∈ L, i ∉ J) (A : Items n) :
    (∫ z, F (observe E (L.toFinset ∪ J) A z) ∂joint n) =
    select L p (fun B => ∫ z, F (observe E J B z) ∂joint n) A := by
  induction L generalizing A with
  | nil => simp [select]
  | cons i L ih =>
    obtain ⟨hi,hl'⟩ := List.nodup_cons.mp hl
    have hx : i ∉ L.toFinset ∪ J := by simp [hi,hj i (by simp)]
    have hh := ih hl' (fun j h => hp j (by simp [h])) (fun j h => hj j (by simp [h]))
    rw [List.toFinset_cons,Finset.insert_union,observe_step hE hx,hp i (by simp),
      hh,hh,select]

def event (O : Items n) (y s : ℝ) (i : Fin n) : Set Seed :=
  if i ∈ O then born y else (quiet start s)ᶜ

def draw (O : Items n) (y s : ℝ) :=
  observe (event O y s) Finset.univ ∅

theorem event_meas (O : Items n) (y s : ℝ) (i : Fin n) : MeasurableSet (event O y s i) := by
  unfold event
  split
  · exact born_meas y
  · exact (quiet_meas _ _).compl

theorem draw_meas (O : Items n) (y s : ℝ) : Measurable (draw O y s) :=
  observe_meas (event_meas O y s) _ _

theorem mem_draw {O : Items n} {z : Seeds n} :
    i ∈ draw O y s z ↔ (i ∈ O ∧ (z i).1 ≤ y) ∨ (i ∉ O ∧ z i ∉ quiet start s) := by
  simp only [draw,observe,Finset.mem_union,Finset.mem_filter]
  by_cases hi : i ∈ O <;> simp [event,hi,born]

theorem draw_mean (O : Items n) (hy : y ∈ Icc (0:ℝ) 1) (hs : s ∈ Icc start 1)
    (F : Objective n) :
    (∫ z, F (draw O y s z) ∂joint n) =
      select O.toList y (select (Finset.univ \ O).toList (prob s) F) ∅ := by
  let S := Finset.univ \ O
  let E := event O y s
  have hE := event_meas O y s
  have ho (i : Fin n) (hi : i ∈ O.toList) : law.real (E i) = y := by
    simp only [E,event,ite_eq_left (mem_toList.mp hi),born_probability hy]
  have hx (i : Fin n) (hi : i ∈ S.toList) : law.real (E i) = prob s := by
    have h := (Finset.mem_sdiff.mp (mem_toList.mp hi)).2
    simp only [E,event,ite_eq_right h,visible_probability hs.1 hs.2]
  have hj (i : Fin n) (hi : i ∈ O.toList) : i ∉ S :=
    fun h => (Finset.mem_sdiff.mp h).2 (mem_toList.mp hi)
  have he : (fun B => ∫ z, F (observe E S B z) ∂joint n) = select S.toList (prob s) F := by
    funext B
    simpa [observe,E] using observe_list hE F (nodup_toList S) hx
      (J:=∅) (by simp) B
  have hh := observe_list hE F (nodup_toList O) ho hj ∅
  rw [he,toList_toFinset,show O ∪ S = Finset.univ by ext; simp [S]] at hh
  exact hh

theorem sample_mean (O : Items n) (hy : y ∈ Icc (0:ℝ) 1) (hs : s ∈ Icc start 1)
    (f : Objective n) (d : Fin n → ℝ) :
    (∫ z, sample f d (draw O y s z) ∂joint n) = H f d O y (prob s) :=
  draw_mean O hy hs (sample f d)

end
end Secretary.General.Forecast.Rings
