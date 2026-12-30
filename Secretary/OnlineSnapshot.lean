import Secretary.BatchEquation

/-! State and independent draw law for a single step of the stored-birth rule after the sample. -/
open MeasureTheory ProbabilityTheory Finset SubmodularSecretary
namespace Secretary.Master.History.Online
open Calendar Payments Coupling Residual Arrival
noncomputable section
variable {n : ℕ} (M : Constraint n) (f : Objective n)

open scoped Classical

abbrev Draw (n : ℕ) := (Fin n → ℝ) × ℝ × ℝ

def drawLaw (n : ℕ) := (birthLaw n).prod (unitBirth.prod unitBirth)

instance (n : ℕ) : IsProbabilityMeasure (drawLaw n) := by unfold drawLaw; infer_instance

abbrev Rows (n : ℕ) := Fin n → Draw n
def rowLaw (n : ℕ) := Measure.pi (fun _ : Fin n => drawLaw n)

instance (n : ℕ) : IsProbabilityMeasure (rowLaw n) := by unfold rowLaw; infer_instance

structure Snapshot (n : ℕ) where
  birth : Fin n → ℝ
  log : Log n
  last : ℝ

def initial (b : Fin n → ℝ) : Snapshot n := ⟨stored cutoff b,[],cutoff⟩

def observe (X : StateTest n) (z : Snapshot n) := X z.birth z.log

def waitFor (z : Snapshot n) (t : ℝ) (u : Fin n → ℝ) : Snapshot n :=
  ⟨batch z.birth (roster M f (bought z.log) (visible z.birth z.last)) z.last t u,z.log,t⟩

def accepts (z : Snapshot n) (e : Fin n) (a r : ℝ) : Prop :=
  currentNominee M (visible z.birth z.last) (bought z.log) e f ∧
    compatible M f (Function.update z.birth e (z.last*a)) ∅ z.log ∧
    r ≤ chance M z.birth e z.last (z.last*a)

def commit (z : Snapshot n) (e : Fin n) (a r : ℝ) : Snapshot n :=
  if accepts M f z e a r then
    ⟨Function.update z.birth e (z.last*a), z.log ++ [(z.last,e)], z.last⟩
  else ⟨Function.update z.birth e z.last, z.log, z.last⟩

def advance (z : Snapshot n) (e : Fin n) (t : ℝ) (d : Draw n) :=
  commit M f (waitFor M f z t d.1) e d.2.1 d.2.2

structure Valid (z : Snapshot n) : Prop where
  time : z.last ∈ Set.Icc cutoff 1
  hidden : stored z.last z.birth = z.birth
  subset : bought z.log ⊆ visible z.birth z.last
  indep : M.indep (bought z.log) = true
  past : ∀ p ∈ z.log, p.1 ≤ z.last

def Good (d : Draw n) : Prop := (∀ i, d.1 i ∈ Set.Icc (0:ℝ) 1) ∧
  d.2.1 ∈ Set.Icc (0:ℝ) 1 ∧ d.2.2 ∈ Set.Icc (0:ℝ) 1

theorem draw_good (n : ℕ) : ∀ᵐ d ∂drawLaw n, Good d := by
  have h : ∀ᵐ u ∂unitBirth, u ∈ Set.Icc (0:ℝ) 1 := ae_restrict_mem measurableSet_Icc
  have hi : ∀ᵐ v ∂unitBirth.prod unitBirth, v.1 ∈ Set.Icc (0:ℝ) 1 ∧ v.2 ∈ Set.Icc (0:ℝ) 1 :=
    (Measure.quasiMeasurePreserving_fst.ae h).and (Measure.quasiMeasurePreserving_snd.ae h)
  unfold drawLaw Good
  exact (Measure.quasiMeasurePreserving_fst.ae (unit_draws n)).and
    (Measure.quasiMeasurePreserving_snd.ae hi)

theorem rows_good (n : ℕ) : ∀ᵐ r ∂rowLaw n, ∀ i, Good (r i) :=
  ae_all_iff.mpr fun i =>
    (measurePreserving_eval (fun _ : Fin n => drawLaw n) i).quasiMeasurePreserving.ae (draw_good n)

theorem initial_valid (b : Fin n → ℝ) : Valid M (initial b) :=
  ⟨⟨le_rfl,cutoff_bounds.2⟩,stored_twice b _,by simp [initial,bought],
    by simpa [initial,bought] using M.empty,by simp [initial]⟩

variable {z : Snapshot n} {e : Fin n} {t a r : ℝ}

theorem wait_valid (hz : Valid M z) (ht : t ∈ Set.Icc z.last 1)
    {u : Fin n → ℝ} (hu : ∀ i, u i ∈ Set.Icc (0:ℝ) 1) :
    Valid M (waitFor M f z t u) ∧
    visible (waitFor M f z t u).birth t = visible z.birth z.last := by
  have hg : roster M f (bought z.log) (visible z.birth z.last) ⊆ visible z.birth z.last := by
    have h := nominee_basis M univ (bought z.log) (visible z.birth z.last)
      (fun i => f (insert i (bought z.log))) hz.subset (subset_univ _) hz.indep
    exact fun i h' => (mem_sdiff.mp (h.1 h')).1
  obtain ⟨he,hc⟩ := batch_valid z.birth (cutoff_bounds.1.trans_le hz.time.1) ht hz.hidden hg hu
  refine ⟨⟨⟨hz.time.1.trans ht.1,ht.2⟩,hc,?_,hz.indep,
    fun p hp => (hz.past p hp).trans ht.1⟩,he⟩
  simpa only [waitFor,he] using hz.subset

theorem commit_valid (hz : Valid M z) (he : e ∉ visible z.birth z.last) (ha : a ≤ 1) (r : ℝ) :
    Valid M (commit M f z e a r) ∧
    (commit M f z e a r).last = z.last ∧
    visible (commit M f z e a r).birth z.last = insert e (visible z.birth z.last) := by
  have he' : z.last < z.birth e := lt_of_not_ge fun h => he ((mem_visible _ _ _).mpr h)
  have hv (v : ℝ) (h : v ≤ z.last) :
      visible (Function.update z.birth e v) z.last = insert e (visible z.birth z.last) := by
    rw [visible_update _ _ _ _ he',ite_eq_left h]
  have hc (v : ℝ) (h : v ≤ z.last) :
      stored z.last (Function.update z.birth e v) = Function.update z.birth e v := by
    rw [stored_update _ _ _ _ h,hz.hidden]
  unfold commit
  split
  next h =>
    have hb := mul_le_of_le_one_right (cutoff_bounds.1.le.trans hz.time.1) ha
    have hk : bought (z.log ++ [(z.last,e)]) = insert e (bought z.log) := by
      simp [bought]
    refine ⟨⟨hz.time,hc _ hb,?_,?_,?_⟩,rfl,hv _ hb⟩
    · simpa only [hk,hv _ hb] using insert_subset_insert e hz.subset
    · simp only [hk]
      exact currentNominee.independent h.1 hz.subset hz.indep
    · intro p hp
      rcases List.mem_append.mp hp with h | h
      · exact hz.past p h
      · rw [List.mem_singleton.mp h]
  · refine ⟨⟨hz.time,hc _ le_rfl,?_,hz.indep,hz.past⟩,rfl,hv _ le_rfl⟩
    simpa only [hv _ le_rfl] using hz.subset.trans (subset_insert e _)

theorem advance_valid (hz : Valid M z) (ht : t ∈ Set.Icc z.last 1)
    (he : e ∉ visible z.birth z.last) {d : Draw n} (hd : Good d) :
    Valid M (advance M f z e t d) ∧
    (advance M f z e t d).last = t ∧
    visible (advance M f z e t d).birth t = insert e (visible z.birth z.last) := by
  obtain ⟨hw,hw'⟩ := wait_valid M f hz ht hd.1
  have h : e ∉ visible (waitFor M f z t d.1).birth t := hw'.symm ▸ he
  obtain ⟨hc,hs,hv⟩ := commit_valid M f hw h hd.2.1.2 d.2.2
  exact ⟨hc,hs,hv.trans (congrArg (insert e) hw')⟩
end
end Secretary.Master.History.Online
