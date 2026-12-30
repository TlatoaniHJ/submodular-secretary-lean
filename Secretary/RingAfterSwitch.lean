import Secretary.RingUniformRate

/-! Sum the after-switch losses over an actual suffix of the replay.
All times in the suffix have the same visible set. -/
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

variable {s t u : ℝ} {z : Seeds n} {O : Items n} {d : Fin n → ℝ}

theorem uniform_suffix (O : Items n) (d : Fin n → ℝ) (hz : Fresh z) (ht : t ≤ 1)
    (hs : freeze ≤ s) (h : s ≤ t) (l r : List (Slot n)) (hl : schedule t z = l ++ r)
    (hr : ∀ a ∈ r, s < time z a) :
    uniformTest M f O d (shown z t) (suffixOptions O r) (l.foldl (step M f z) (∅,∅)) ≤
      readTest M f O t t (uniformTest M f O d) z +
        ∑ a ∈ r.toFinset, postedAt M f O s t (uniformFee M f O d) z a := by
  induction r generalizing l with
  | nil =>
    rw [List.append_nil] at hl
    have he : suffixOptions O [] = options O t t z := by
      ext i
      simp [suffixOptions,options,quiet,avoids,active]
    simp [readTest,outlook,replay,hl,he]
  | cons a r ih =>
    have hn := schedule_nodup t z
    rw [hl,List.nodup_append] at hn
    have hne : a ∉ r.toFinset := by simpa using (List.nodup_cons.mp hn.2.1).1
    have hp := ih (l ++ [a]) (by simpa using hl) (fun b hb => hr b (List.mem_cons_of_mem _ hb))
    have hx := hr a (by simp)
    have he := shown_frozen z (hs.trans hx.le) (hs.trans h)
    rw [List.foldl_append,List.foldl_cons,List.foldl_nil,step,he] at hp
    rw [suffixOptions_cons,List.toFinset_cons,Finset.sum_insert hne,postedAt_eq M f O _ hz ht hl hx,
      he,uniformFee,add_comm (max _ _),← add_assoc]
    exact le_trans (sub_le_iff_le_add'.mp (le_max_right _ _)) (add_le_add hp le_rfl)

theorem uniform_path (O : Items n) (d : Fin n → ℝ) (hz : Fresh z) (hs : freeze ≤ s)
    (h : s ≤ t) (ht : t ≤ 1) :
    readTest M f O s t (uniformTest M f O d) z ≤ readTest M f O t t (uniformTest M f O d) z +
      fees (weightedFees (assess M f O (uniformFee M f O d) t) (afterDate s) t) z := by
  obtain ⟨r,hr⟩ := schedule_prefix z h
  have hh := schedule_suffix hr.symm
  have he := uniform_suffix M f O d hz ht hs h _ _ hr.symm (fun b hb => ((hh b).mp hb).2)
  have hs' : start ≤ s := le_trans (by norm_num [start,freeze]) hs
  rw [suffixOptions_eq O hs' hh,← shown_frozen z hs (hs.trans h)] at he
  exact he.trans (add_le_add le_rfl
    (postedAt_le M f O _ (uniformFee_bounded M f O d t) s _ _ hr.symm))

variable {f}

theorem uniform_path_mean (hf : Submodular f) (hd : Caps f O d)
    (hu : freeze ≤ u) (hs : u ≤ s) (h : s ≤ t) (ht : t ≤ 1) :
    thinMean M f O d u t s ≤ thinMean M f O d u t t +
      ∫ y in s..t, speed t * uniformRate M f O d t y := by
  have hs' : start ≤ s := le_trans (by norm_num [start,freeze]) (hu.trans hs)
  have hi := readTest_int M f O t t (uniformTest M f O d)
  have hb := uniformFee_bounded M f O d t
  have hj := (hb.weighted (afterDate_weight s t)).fees_int
  rw [uniformMean_eq M hf hd hu hs h ht,uniformMean_eq M hf hd hu (hs.trans h) le_rfl ht,
    intervalIntegral.integral_const_mul,← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (speed_positive (hs'.trans h)).le
  have he := hb.weighted_mean (afterDate_weight s t) ⟨hs'.trans h,ht⟩
  rw [afterDate_integral hs' h] at he
  unfold uniformRate
  rw [← he,← integral_add hi hj]
  exact integral_mono_ae (readTest_int ..) (hi.fun_add hj) (fresh.mono
    fun _ hz => uniform_path M f O d hz (hu.trans hs) h ht)

theorem after_switch (hn : Normalized f) (hp : Nonnegative f) (hf : Submodular f)
    (hd : Caps f O d) (ho : Best M f O) (hu : freeze ≤ u) (ht : t ≤ 1) :
    AfterSwitch M f O d u t := by
  intro s hs
  have he : start ≤ u := le_trans (by norm_num [start,freeze]) hu
  have hsub := Set.Icc_subset_Icc (he.trans hs.1) ht
  have hsub' : Set.uIcc s t ⊆ Set.uIcc start 1 := by
    rwa [Set.uIcc_of_le hs.2,Set.uIcc_of_le span]
  have hi := inputs M hn hp hf hd ho
  have hj := (thinMean_int M hf hd he t).continuousOn_mul
    (speed_cont.sub (continuousOn_const (c:=(1:ℝ))))
  refine (uniform_path_mean M hf hd hu hs.1 hs.2 ht).trans (add_le_add le_rfl ?_)
  refine intervalIntegral.integral_mono_ae_restrict hs.2
    (((uniformRate_int M f O d t).const_mul _).mono_set hsub')
    ((hj.add (hi.n.add hi.g)).mono_set hsub') ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc,ae_restrict_of_ae_restrict_of_subset hsub
    (uniformRate_bound M hn hf hd hu ht)] with y hy h
  exact h (hs.1.trans hy.1) hy.2

/-- The remaining estimates involve the period strictly before each
switch, with the preload comparison for the two sample branches. -/
def EarlyChanges (M : Constraint n) (f : Objective n) (O : Items n) (d : Fin n → ℝ) (i : Kind) :=
  let u := day i.switch
  ∀ᵐ t ∂window, u ≤ t → ∃ b : ℝ → ℝ, FiniteInt b ∧
    (b ≤ᵐ[volume.restrict (Icc start u)] deriv (N M f d)) ∧
    BeforeSwitch M f O d u t b ∧
    (i ≠ .thinned → preload (profile M f O d) (f O) u (sampleMean M f O d u t start) b)

theorem estimates_of_early (hn : Normalized f) (hp : Nonnegative f) (hf : Submodular f)
    (hd : Caps f O d) (ho : Best M f O)
    (h : ∀ i : Kind, i ≠ .ordered → EarlyChanges M f O d i) :
    Estimates M f O d := by
  apply estimates_of_changes M hn hp hf hd ho
  intro i hi
  have hu : freeze ≤ day i.switch := by cases i <;> norm_num [day,Kind.switch,freeze]
  filter_upwards [interior,h i hi] with t ht h'
  exact fun hle => ⟨after_switch M hn hp hf hd ho hu ht.2.le,h' hle⟩

end
end Secretary.General.Forecast.Rings
