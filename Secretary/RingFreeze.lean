import Secretary.RingRank

/-! After the freeze the visible set stops growing. A purchase decreases
the remaining rank area by at least its excess gain. -/
open Set MeasureTheory ProbabilityTheory
open scoped NNReal
namespace Secretary.General.Forecast.Rings
open Combination Enclosure.Program
noncomputable section

open Finset SubmodularSecretary
open scoped Classical
variable {n : ℕ} (M : Constraint n) {f : Objective n} (d : Fin n → ℝ)
    {q : State n} {S : Items n} {i : Fin n}

theorem rank_step (hf : Submodular f) (hi : i ∉ q.1) (hs : i ∈ S)
    {r : State n} (hr : r.1 = insert i q.1) (hp : q.2 ⊆ r.2) (hv : Valid M r)
    (u : ℝ) :
    (if u ∈ Ioc (d i) (gain f q.2 i) then 1 else 0) + rank M f d S r u ≤ rank M f d S q u := by
  let Y := fun p : State n => high f d p.2 (S \ p.1) u
  have hy : Y r ⊆ Y q := by
    intro j hj
    obtain ⟨ht,hu,hg⟩ := Finset.mem_filter.mp hj
    obtain ⟨hj',hj''⟩ := Finset.mem_sdiff.mp ht
    rw [hr] at hj''
    exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hj',fun h =>
      hj'' (Finset.mem_insert_of_mem h)⟩,hu,hg.trans (max_le (le_max_left _ _) (gain_le hf hp j))⟩
  have hl := M.rank_lower r.1 (r.1 ∪ Y r) hv.2 Finset.subset_union_left
  have he : r.1.card = q.1.card + 1 := by rw [hr,Finset.card_insert_of_notMem hi]
  change _ + (M.rank (r.1 ∪ Y r) - r.1.card) ≤ M.rank (q.1 ∪ Y q) - q.1.card
  split
  next hu =>
    have hx : i ∈ Y q := Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hs,hi⟩,hu⟩
    have ht : r.1 ∪ Y r ⊆ q.1 ∪ Y q := by
      rw [hr]
      exact Finset.union_subset (insert_subset (mem_union_right _ hx) Finset.subset_union_left)
        (hy.trans Finset.subset_union_right)
    have hh := M.rank_mono ht
    omega
  · have ht : r.1 ∪ Y r ⊆ insert i (q.1 ∪ Y q) := by
      rw [hr,Finset.insert_union]
      exact Finset.insert_subset_insert _ (Finset.union_subset_union Finset.Subset.rfl hy)
    have hh := (M.rank_mono ht).trans (M.rank_insert_le _ i)
    omega

theorem area_broad {T : Items n} (hst : S ⊆ T) (hf : Submodular f) (hd : ∀ i, 0 ≤ d i)
    (hq : Valid M q) (hs : q.1 ⊆ S) (i : Fin n) :
    let r := purchase M f S i q
    extra f d q r i + area M f d T r ≤ area M f d T q := by
  let r := purchase M f S i q
  by_cases hi : i ∈ choices M f S q
  · have hg := (Arrival.nominee_basis M S q.1 S (fun j => f (insert j q.2))
      hs Finset.Subset.rfl hq.2).1
    obtain ⟨his,hiq⟩ := Finset.mem_sdiff.mp (hg hi)
    have hr : r.1 = insert i q.1 := by simp [r,purchase,hi]
    have hp : q.2 ⊆ r.2 := by
      simp only [r,purchase,ite_eq_left hi]
      split
      · exact subset_insert _ _
      exact Finset.Subset.rfl
    have hv : Valid M r := (purchase_valid M f hq hs i).1
    have hr' : r.1 ⊆ T := hr.symm ▸ insert_subset (hst his) (hs.trans hst)
    let L := Ioc (d i) (gain f q.2 i)
    have hl : Integrable (L.indicator (fun _ => (1:ℝ))) volume :=
      (integrable_indicator_iff measurableSet_Ioc).mpr (integrableOn_const measure_Ioc_lt_top.ne)
    have he : extra f d q r i = ∫ u, L.indicator (fun _ => (1:ℝ)) u := by
      have hg' : f r.2 - f q.2 = gain f q.2 i := by
        simp only [r,purchase,ite_eq_left hi,gain]
        split
        next h => rw [max_eq_right (sub_nonneg.mpr h.le)]
        next h => rw [sub_self,max_eq_left (sub_nonpos.mpr (le_of_not_gt h))]
      rw [extra,hg',integral_indicator_const _ measurableSet_Ioc,smul_eq_mul,mul_one,
        Real.volume_real_Ioc,max_comm]
    change extra f d q r i + _ ≤ _
    rw [he,area,area,← integral_add hl (rank_int M f d hv hr' hd)]
    refine integral_mono (hl.add (rank_int M f d hv hr' hd)) (rank_int M f d hq (hs.trans hst) hd) ?_
    intro u
    have hh := rank_step M d hf hiq (hst his) hr hp hv u
    simp only [Set.indicator,L]
    split_ifs at * <;> exact_mod_cast hh
  · simp [purchase,hi,extra,max_eq_left (neg_nonpos.mpr (hd i))]

theorem area_step (hf : Submodular f) (hd : ∀ i, 0 ≤ d i)
    (hq : Valid M q) (hs : q.1 ⊆ S) (i : Fin n) :
    let r := purchase M f S i q
    extra f d q r i + area M f d S r ≤ area M f d S q :=
  area_broad M d Finset.Subset.rfl hf hd hq hs i

theorem area_fold (hf : Submodular f) (hd : ∀ i, 0 ≤ d i)
    (hq : Valid M q) (hs : q.1 ⊆ S) (z : Seeds n) (l : List (Slot n))
    (hl : ∀ a ∈ l, shown z (time z a) = S ∧ a.1 ∈ S) :
    accumulated M f d z q l + area M f d S (l.foldl (step M f z) q) ≤ area M f d S q := by
  induction l generalizing q with
  | nil => simp [accumulated]
  | cons a l ih =>
    obtain ⟨ha,hi⟩ := hl a (by simp)
    obtain ⟨hr,hb⟩ := purchase_valid M f hq hs a.1
    have ht := ih hr (hb.trans (insert_subset hi hs)) fun b h => hl b (List.mem_cons_of_mem a h)
    rw [List.foldl_cons,accumulated,show step M f z q a = purchase M f S a.1 q by rw [step,ha]]
    exact (add_assoc ..).le.trans ((add_le_add le_rfl ht).trans (area_step M d hf hd hq hs _))

variable {s t : ℝ}

theorem shown_freeze (z : Seeds n) (hs : freeze ≤ s) : shown z s = shown z freeze := by
  ext i
  rw [shown_mem,shown_mem,horizon,horizon,min_eq_right hs,min_self]

theorem late_area (hf : Submodular f) (hd : ∀ i, 0 ≤ d i) (hs : freeze ≤ s) (hst : s ≤ t)
    (z : Seeds n) :
    excess M f d t z + area M f d (shown z t) (replay M f t z) ≤
    excess M f d s z + area M f d (shown z s) (replay M f s z) := by
  obtain ⟨l,hl⟩ := schedule_prefix z hst
  have he : l.filter (through z s) = [] := by
    have h : (schedule t z).filter (through z s) = schedule s z := by
      rw [schedule,filter_sort,raw_filter z hst,schedule]
    have h' : (schedule s z).filter (through z s) = schedule s z :=
      List.filter_eq_self.mpr fun _ ha => decide_eq_true (mem_schedule.mp ha).2.2.2
    rw [← hl,List.filter_append,h'] at h
    simpa using h
  obtain ⟨hv,hq⟩ := replay_valid M f s z
  have hx := area_fold M d hf hd hv hq z l (by
    intro a ha
    have hm : a ∈ schedule t z := by rw [← hl]; exact List.mem_append_right _ ha
    have hu : s < time z a := lt_of_not_ge fun h =>
      List.filter_eq_nil_iff.mp he a ha (decide_eq_true h)
    have hw := shown_freeze z (hs.trans hu.le)
    have hy : shown z (time z a) = shown z s := by rw [hw,shown_freeze z hs]
    exact ⟨hy,hy ▸ shown_mem.mpr (mem_schedule.mp hm).2.1⟩)
  have hS : shown z t = shown z s := by rw [shown_freeze z hs,shown_freeze z (hs.trans hst)]
  unfold excess replay
  rw [hS,← hl,split_extra,List.foldl_append,add_assoc]
  exact add_le_add le_rfl hx

variable (f)

def R (s : ℝ) := ∫ z, area M f d (shown z s) (replay M f s z) ∂joint n

def Phi (s : ℝ) := speed s * (N M f d s + R M f d s)

def nomineesValue (q : State n) (S : Items n) :=
  prize f d q.2 (choices M f S q)

def nomineeRate (s : ℝ) :=
  speed s * ∫ z, nomineesValue M f d (replay M f s z) (shown z s) ∂joint n

theorem area_int (s : ℝ) :
    Integrable (fun z => area M f d (shown z s) (replay M f s z)) (joint n) :=
  finite_int (a:=fun z => (shown z s,replay M f s z)) (fun p : Items n × State n => area M f d p.1 p.2)
    ((shown_meas (t:=fun _ => s) measurable_const).prodMk (replay_meas M f s))

theorem nomineesValue_int (s : ℝ) :
    Integrable (fun z => nomineesValue M f d (replay M f s z) (shown z s)) (joint n) :=
  finite_int (a:=fun z => (shown z s,replay M f s z)) (fun p : Items n × State n => nomineesValue M f d p.2 p.1)
    ((shown_meas (t:=fun _ => s) measurable_const).prodMk (replay_meas M f s))

theorem Phi_bounds (hd : ∀ i, 0 ≤ d i) (hs : start ≤ s) :
    speed s * N M f d s + nomineeRate M f d s ≤ Phi M f d s ∧
    Phi M f d s ≤ N M f d s / horizon s + nomineeRate M f 0 s := by
  have hh (z : Seeds n) :=
    area_bounds M f d (replay_valid M f s z).1 (replay_valid M f s z).2 hd
  have hl := integral_mono (nomineesValue_int M f d s) (area_int M f d s)
    (fun z => (hh z).1)
  have hu := integral_mono (area_int M f d s) (nomineesValue_int M f 0 s)
    (fun z => (hh z).2)
  have hp := (speed_positive hs).le
  rw [Phi,mul_add,div_eq_mul_inv,mul_comm (N M f d s)]
  exact ⟨add_le_add le_rfl (mul_le_mul_of_nonneg_left hl hp),
    add_le_add le_rfl (mul_le_mul_of_nonneg_left hu hp)⟩

theorem Phi_nonneg {O : Items n} (hn : Normalized f) (hf : Submodular f) (hd : Caps f O d)
    (hs : start ≤ s) : 0 ≤ Phi M f d s :=
  mul_nonneg (speed_positive hs).le (add_nonneg
    (integral_nonneg fun z => (account M hn hf hd s z).1)
    (integral_nonneg fun _ => integral_nonneg fun _ => Nat.cast_nonneg _))

theorem Phi_late {O : Items n} (hn : Normalized f) (hf : Submodular f) (hd : Caps f O d) :
    AntitoneOn (Phi M f d) (Ici freeze) := by
  intro s hs t ht hst
  have h := integral_mono ((excess_int M hn hf hd t).add (area_int M f d t))
    ((excess_int M hn hf hd s).add (area_int M f d s)) (late_area M d hf hd.nonneg hs hst)
  simp only [Pi.add_apply] at h
  rw [integral_add (excess_int M hn hf hd t) (area_int M f d t),
    integral_add (excess_int M hn hf hd s) (area_int M f d s)] at h
  rw [Phi,Phi,speed,speed,horizon,horizon,min_eq_right (show freeze ≤ t from ht),
    min_eq_right (show freeze ≤ s from hs)]
  exact mul_le_mul_of_nonneg_left h (inv_nonneg.mpr freeze_pos.le)

end
end Secretary.General.Forecast.Rings
