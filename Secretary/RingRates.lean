import Secretary.RingAccounting

/-! A bound on the probability of any visible ring in a short interval. -/
open Set MeasureTheory ProbabilityTheory
open scoped NNReal
namespace Secretary.General.Forecast.Rings
open Combination Enclosure.Program
noncomputable section

open Finset SubmodularSecretary
variable {n : ℕ} {s t : ℝ}

theorem quiet_lower (hs : start ≤ s) (hst : s ≤ t) (ht : t ≤ 1) :
    1 - (t-s) * start⁻¹ ≤ law.real (quiet s t) := by
  have hi : FiniteInt speed := speed_cont.intervalIntegrable
  have hu : (∫ y in s..t, speed y) ≤ (t-s) * start⁻¹ := by
    rw [← smul_eq_mul,← intervalIntegral.integral_const]
    apply intervalIntegral.integral_mono_on hst (hi.mono_set (subregion hs ht hst))
      intervalIntegrable_const
    intro y hy
    exact (inv_le_inv₀ (start_lt.1.trans_le (hor_range (hs.trans hy.1)).1)
      start_lt.1).mpr (hor_range (hs.trans hy.1)).1
  have hh : 1 - (t-s)*start⁻¹ ≤ survival s t 0 := by
    rw [survival_visible hs hst ht (start_lt.1.le.trans (hor_range hs).1),← no_point hs hst ht]
    exact le_trans (by linarith only [hu]) (Real.add_one_le_exp _)
  rw [quiet_probability hs hst ht,← survival_integral hs hst ht]
  have hm := survival_mono hs hst ht
  have he := intervalIntegral.integral_mono_on (μ:=volume) (a:=0) (b:=1) zero_le_one
    (intervalIntegrable_const (c:=survival s t 0)) hm.intervalIntegrable
    (fun _ h => hm h.1)
  exact hh.trans (by simpa using he)

def busy (n : ℕ) (s t : ℝ) :=
  ⋃ i : Fin n, (fun z : Seeds n => z i) ⁻¹' (quiet s t)ᶜ

theorem busy_meas (n : ℕ) (s t : ℝ) : MeasurableSet (busy n s t) :=
  MeasurableSet.iUnion fun i => (quiet_meas _ _).compl.preimage (measurable_pi_apply i)

theorem busy_bound (n : ℕ) (hs : start ≤ s) (hst : s ≤ t) (ht : t ≤ 1) :
    (joint n).real (busy n s t) ≤ n * ((t-s)*start⁻¹) := by
  let E := fun i : Fin n => (fun z : Seeds n => z i) ⁻¹' (quiet s t)ᶜ
  have he (i : Fin n) : (joint n).real (E i) = 1 - law.real (quiet s t) := by
    have hm : Measurable (Function.eval i : Seeds n → Seed) := measurable_pi_apply i
    rw [← probReal_univ (μ:=law),← measureReal_compl (quiet_meas s t)]
    change ((joint n) (Function.eval i ⁻¹' (quiet s t)ᶜ)).toReal = _
    rw [← Measure.map_apply hm (quiet_meas _ _).compl,joint,Measure.pi_map_eval]
    simp [Measure.real]
  have hh := measureReal_biUnion_finset_le (μ:=joint n) Finset.univ E
  simp only [Finset.mem_univ,iUnion_true,he,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left (by linarith only [quiet_lower hs hst ht])
    (Nat.cast_nonneg n))

theorem no_change (z : Seeds n) (hst : s ≤ t) (hz : z ∉ busy n s t) :
    schedule s z = schedule t z := by
  have he : (schedule t z).filter (through z s) = schedule t z := by
    apply List.filter_eq_self.mpr
    intro a ha
    apply decide_eq_true
    by_contra! h
    obtain ⟨hj,hb,_,hu⟩ := mem_schedule.mp ha
    exact hz (Set.mem_iUnion.mpr ⟨a.1,fun hq => hq a.2 hj ⟨hb,h,hu⟩⟩)
  rwa [schedule,filter_sort,raw_filter z hst] at he

variable (M : Constraint n) {f : Objective n} {O : Items n} {d : Fin n → ℝ}

theorem gain_modulus (hf : Nonnegative f) (ho : Best M f O)
    (hs : start ≤ s) (hst : s ≤ t) (ht : t ≤ 1) :
    G M f t - G M f s ≤ f O * n * start⁻¹ * (t-s) := by
  have he (z : Seeds n) : reward M f t z - reward M f s z ≤
      (busy n s t).indicator (fun _ => f O) z := by
    by_cases h : z ∈ busy n s t
    · rw [Set.indicator_of_mem h]
      have hp := (replay_valid M f t z).1
      exact (sub_le_self _ (hf _)).trans (ho.2 _ (M.hereditary hp.1 hp.2))
    · simp [Set.indicator_of_notMem h,reward,replay,no_change z hst h]
  rw [G,G,← integral_sub (reward_int M f t) (reward_int M f s)]
  have hi := (integrable_const (μ:=joint n) (f O)).indicator (busy_meas n s t)
  refine (integral_mono ((reward_int M f t).sub (reward_int M f s)) hi he).trans ?_
  rw [integral_indicator_const _ (busy_meas n s t),smul_eq_mul]
  apply (mul_le_mul_of_nonneg_right (busy_bound n hs hst ht) (hf O)).trans
  exact le_of_eq (by ring)

theorem split_extra (f : Objective n) (d : Fin n → ℝ) (z : Seeds n)
    (q : State n) (l r : List (Slot n)) :
    accumulated M f d z q (l ++ r) =
    accumulated M f d z q l + accumulated M f d z (l.foldl (step M f z) q) r := by
  induction l generalizing q with
  | nil => simp [accumulated]
  | cons a l ih => simp [accumulated,ih,add_assoc]

theorem extra_increment (hf : Submodular f) (hd : ∀ i, 0 ≤ d i) (z : Seeds n)
    (h : s ≤ t) : excess M f d t z - excess M f d s z ∈
    Icc 0 (reward M f t z - reward M f s z) := by
  obtain ⟨l,hl⟩ := schedule_prefix z h
  obtain ⟨ha,hb,_⟩ := fold_account M hf hd z (replay M f s z) l
  unfold excess reward replay
  rw [← hl,List.foldl_append,split_extra,add_sub_cancel_left]
  exact ⟨ha,hb⟩

theorem N_increment (hn : Normalized f) (hf : Submodular f) (hd : Caps f O d)
    (h : s ≤ t) : N M f d t - N M f d s ∈ Icc 0 (G M f t - G M f s) := by
  have hi := excess_int M hn hf hd
  rw [N,N,← integral_sub (hi t) (hi s),G,G,← integral_sub (reward_int M f t) (reward_int M f s)]
  have hx (z : Seeds n) := extra_increment M hf hd.nonneg z h
  exact ⟨integral_nonneg (fun z => (hx z).1),
    integral_mono ((hi t).sub (hi s)) ((reward_int M f t).sub (reward_int M f s))
      fun z => (hx z).2⟩

theorem N_mono (hn : Normalized f) (hf : Submodular f) (hd : Caps f O d) :
    Monotone (N M f d) :=
  fun _ _ h => sub_nonneg.mp (N_increment M hn hf hd h).1

theorem rate_bounds (hn : Normalized f) (hf : Submodular f) (hd : Caps f O d) :
    ∀ᵐ t ∂window, 0 ≤ deriv (N M f d) t ∧ deriv (N M f d) t ≤ deriv (G M f) t := by
  have h := N_mono M hn hf hd
  have hu : Monotone (G M f - N M f d) := by
    intro s t hst
    simp only [Pi.sub_apply]
    linarith only [(N_increment M hn hf hd hst).2]
  filter_upwards [ae_restrict_of_ae (G_mono M f).ae_differentiableAt,
    ae_restrict_of_ae h.ae_differentiableAt] with t hg hn'
  exact ⟨h.deriv_nonneg,sub_nonneg.mp (by rw [← deriv_sub hg hn']; exact hu.deriv_nonneg)⟩

theorem ac_of_growth {g : ℝ → ℝ} {C : ℝ} (hc : 0 ≤ C) (hm : Monotone g)
    (hg : ∀ {s t}, start ≤ s → s ≤ t → t ≤ 1 → g t - g s ≤ C * (t - s)) :
    AbsolutelyContinuousOnInterval g start 1 := by
  have hh (s t : ℝ) (hs : start ≤ s) (hst : s ≤ t) (ht : t ≤ 1) :
      dist (g t) (g s) ≤ C * dist t s := by
    rw [Real.dist_eq,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (hm hst)),
      abs_of_nonneg (sub_nonneg.mpr hst)]
    exact hg hs hst ht
  apply LipschitzOnWith.absolutelyContinuousOnInterval (K:=⟨C,hc⟩)
  apply LipschitzOnWith.of_dist_le_mul
  rw [uIcc_of_le span]
  intro s hs t ht
  rcases le_total s t with h|h
  · rw [dist_comm,dist_comm s]
    exact hh s t hs.1 h ht.2
  exact hh t s ht.1 h hs.2

theorem G_ac (hp : Nonnegative f) (ho : Best M f O) :
    AbsolutelyContinuousOnInterval (G M f) start 1 :=
  ac_of_growth (mul_nonneg (mul_nonneg (hp O) (Nat.cast_nonneg n)) (inv_nonneg.mpr start_lt.1.le))
    (G_mono M f) (fun hs hst ht => gain_modulus M hp ho hs hst ht)

theorem N_ac (hn : Normalized f) (hp : Nonnegative f) (hf : Submodular f) (hd : Caps f O d)
    (ho : Best M f O) : AbsolutelyContinuousOnInterval (N M f d) start 1 :=
  ac_of_growth (mul_nonneg (mul_nonneg (hp O) (Nat.cast_nonneg n)) (inv_nonneg.mpr start_lt.1.le))
    (N_mono M hn hf hd) fun hs hst ht =>
      (N_increment M hn hf hd hst).2.trans (gain_modulus M hp ho hs hst ht)

theorem schedule_start (z : Seeds n) : schedule start z = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro a ha
  obtain ⟨_,_,hl,hu⟩ := mem_schedule.mp ha
  exact hl.not_ge hu

theorem G_eq (hn : Normalized f) (hp : Nonnegative f) (ho : Best M f O)
    (ht : t ∈ Icc start 1) : cum start (deriv (G M f)) t = G M f t := by
  have h : G M f start = 0 := by
    simp [G,reward,replay,schedule_start,show f ∅ = 0 from hn]
  rw [cum,((G_ac M hp ho).mono (subregion le_rfl ht.2 ht.1)).integral_deriv_eq_sub,h,sub_zero]

theorem N_eq (hn : Normalized f) (hp : Nonnegative f) (hf : Submodular f) (hd : Caps f O d)
    (ho : Best M f O) (ht : t ∈ Icc start 1) :
    cum start (deriv (N M f d)) t = N M f d t := by
  have h : N M f d start = 0 := by simp [N,excess,schedule_start,accumulated]
  rw [cum,((N_ac M hn hp hf hd ho).mono (subregion le_rfl ht.2 ht.1)).integral_deriv_eq_sub,
    h,sub_zero]

end
end Secretary.General.Forecast.Rings
