import Secretary.RingSampleDecay

/-! The sample charge is a bounded measurable fee, posted on the
clock with its current mark removed. -/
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

variable (O : Items n) (d : Fin n → ℝ) (u t : ℝ)

def sampleFee : Fee n := fun c z y =>
  if y ∈ Icc start u then
    if c ∈ choices M f (shown z y) (stateAt M f z y) then
      sampleRise f O d (options O y t z) (stateAt M f z y).2 (thinProb y u 0 ∘ z) c
    else 0
  else 0

theorem sampleFee_meas (c : Fin n) :
    Measurable (Function.uncurry (sampleFee M f O d u t c)) := by
  have hc : MeasurableSet {x : Seeds n × ℝ |
      c ∈ choices M f (shown x.1 x.2) (stateAt M f x.1 x.2)} :=
    (shown_joint.prodMk (stateAt_meas M f))
      (Set.to_countable {a : Items n × State n | c ∈ choices M f a.1 a.2}).measurableSet
  have he : Measurable (fun x : (Items n × Items n) × (Fin n → ℝ) =>
      coinMean O.toList x.2 (pinGap f O d x.1.1 x.1.2 c) ∅) := by
    apply measurable_from_prod_countable_right
    exact fun a => coinMean_meas O.toList (pinGap f O d a.1 a.2 c) ∅
  have hgap := he.comp (((options_joint O t).prodMk (stateAt_meas M f).snd).prodMk
    (earlyProb_meas u 0))
  have hw := (measurable_pi_apply c).comp
    (earlyWeight_meas f O d u 0 (stateAt_meas M f) (options_joint O t))
  have hp := (measurable_pi_apply c).comp (earlyProb_meas (n:=n) u 0)
  exact Measurable.ite (measurableSet_Icc.preimage measurable_snd)
    (Measurable.ite hc (hgap.add ((measurable_const.sub hp).mul hw)) measurable_const)
    measurable_const

variable {f O d u}

theorem sampleFee_range (hf : Submodular f) (hd : Caps f O d) (u : ℝ)
    (c : Fin n) (z : Seeds n) (y : ℝ) :
    sampleFee M f O d u t c z y ∈ Icc 0 (ceiling f) := by
  have h₀ : 0 ≤ ceiling f := (le_max_left _ _).trans (ceiling_ge f ∅ c)
  unfold sampleFee
  split
  next hy =>
    split
    · have h := sampleRise_range (options O y t z) (stateAt M f z y).2 c hf hd
        (p:=thinProb y u 0 ∘ z)
        (fun i => thinProb_range hy.1 (hy.1.trans hy.2) ⟨le_rfl,zero_le_one⟩ (z i))
      exact ⟨h.1,h.2.trans (ceiling_ge f _ _)⟩
    exact ⟨le_rfl,h₀⟩
  exact ⟨le_rfl,h₀⟩

theorem sampleFee_bounded (hf : Submodular f) (hd : Caps f O d) (u : ℝ) :
    BoundedFee (sampleFee M f O d u t) :=
  ⟨sampleFee_meas M f O d u t, fun c z y => (sampleFee_range M t hf hd u c z y).1,
    ceiling f, fun c z y => (sampleFee_range M t hf hd u c z y).2⟩

theorem sampleFee_schedule (f : Objective n) (O : Items n) (d : Fin n → ℝ)
    (hu : u ≤ 1) (z : Seeds n) :
    fees (weightedFees (sampleFee M f O d u t) (fun _ => 1) u) z =
      ∑ a ∈ (schedule u z).toFinset, posted (weightedFees (sampleFee M f O d u t)
        (fun _ => 1) u) z a := by
  rw [fees_slots]
  symm
  refine Finset.sum_subset (fun a ha => mem_allSlots.mpr
    (mem_schedule.mp (List.mem_toFinset.mp ha)).1) ?_
  intro a ha hn
  unfold posted weightedFees
  split
  next hy =>
    have hv := replay_valid M f (time z a) (remove a.1 a.2 z)
    rw [sampleFee,ite_eq_left (Ioc_subset_Icc_self hy),stateAt_eq _ _ _ (hy.2.trans hu)]
    split
    next hc =>
      have hh := shown_mem.mp (Finset.mem_sdiff.mp (choice_mem M f hv.1 hv.2 hc)).1
      rw [remove_birth] at hh
      exact (hn (List.mem_toFinset.mpr (mem_schedule.mpr ⟨mem_allSlots.mp ha,hh,hy⟩))).elim
    exact mul_zero _
  rfl

theorem sampleFee_post (hf : Submodular f) (hd : Caps f O d)
    {z : Seeds n} {a : Slot n} (hz : Fresh z) (hu : u ≤ 1) (ha : a ∈ schedule u z) :
    posted (weightedFees (sampleFee M f O d u t) (fun _ => 1) u) z a ≤
      -pathDrop M f O t z (samplePath f O d u z) a := by
  obtain ⟨hv,_,hl,hr⟩ := mem_schedule.mp ha
  have hm : time z a ∈ Ioc start u := ⟨hl,hr⟩
  have he : shown (remove a.1 a.2 z) (time z a) = shown z (time z a) := by
    ext i
    simp only [shown_mem,remove_birth]
  have hp : thinProb (time z a) u 0 ∘ remove a.1 a.2 z = thinProb (time z a) u 0 ∘ z := by
    ext i
    simp only [Function.comp_apply,thinProb,remove_birth]
  rw [posted,weightedFees,ite_eq_left hm,one_mul,sampleFee,ite_eq_left (Ioc_subset_Icc_self hm),
    stateAt_eq M f _ (hr.trans hu),options_remove O t hv le_rfl,he,hp,
    pathDrop,alongPath,replay_at_mark M f hz ha,neg_sub,le_sub_iff_add_le',step]
  exact sampleWorth_purchase M _ _ hf hd (p:=thinProb (time z a) u 0 ∘ z)
    (fun i => thinProb_range hl.le (hl.le.trans hr) ⟨le_rfl,zero_le_one⟩ (z i)) _ _

theorem sampleFee_path (hf : Submodular f) (hd : Caps f O d)
    {z : Seeds n} (hz : Fresh z) (hu : u ∈ Icc start 1) (ht : u ≤ t) :
    sampleAt M f O d u start t z +
        fees (weightedFees (sampleFee M f O d u t) (fun _ => 1) u) z ≤
      sampleAt M f O d u u t z +
        ∫ y in start..u, alongPath M f O t z (sampleDecay f O d u z) y := by
  have he := (path_integral M f O (sample_segments M f O d z hu) hz le_rfl hu.1 ht
    (l:=schedule u z) (by simp [schedule_start])).2
  have hh := Finset.sum_le_sum (s:=(schedule u z).toFinset) (fun a ha =>
    sampleFee_post M t hf hd hz hu.2 (List.mem_toFinset.mp ha))
  rw [Finset.sum_neg_distrib] at hh
  rw [sampleFee_schedule M t f O d hu.2,sampleAt_fixed,sampleAt_fixed]
  simp only [alongPath,samplePath,intervalIntegral.integral_neg] at he ⊢
  linarith only [hh,he]

end
end Secretary.General.Forecast.Rings
