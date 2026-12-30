import Secretary.StopPlan

/-! Process the points of a marked clock in time order. The dummy
values of the constructor outside the active interval are never
recorded. -/
open MeasureTheory Set
open scoped NNReal
namespace Secretary.RankStop

variable {k : ℕ}
noncomputable section

open Residual (unitBirth)

scoped instance stopDefault : Inhabited Stop := ⟨⟨0,1,by decide,le_rfl,zero_le_one⟩⟩

def stopCode (e : Stop) := (e.time,e.rank)

scoped instance stopSpace : MeasurableSpace Stop := MeasurableSpace.comap stopCode inferInstance

theorem stopCode_iff {Ω : Type} [MeasurableSpace Ω] {g : Ω → Stop} :
    Measurable g ↔ Measurable (fun ω => stopCode (g ω)) := by
  rw [measurable_iff_comap_le,measurable_iff_comap_le]
  exact iff_of_eq (congrArg (· ≤ _) MeasurableSpace.comap_comp)

variable (p : Plan k)

def offered (l : List Stop) (t : ℝ) : Stop :=
  ⟨max 0 (min t 1),max 1 (stopRank p l t),by omega, le_max_left _ _,
    max_le zero_le_one (min_le_right _ _)⟩

def eligible (l : List Stop) (t : ℝ) :=
  cutoffTime p < t ∧ t ≤ 1 ∧ 0 < stopRank p l t

theorem offered_eq {l : List Stop} {t : ℝ} (h : eligible p l t) :
    (offered p l t).time = t ∧ (offered p l t).rank = stopRank p l t := by
  simp [offered,min_eq_left h.2.1,max_eq_right ((cutoffTime_pos p).trans h.1).le,
    Nat.succ_le_of_lt h.2.2]

open scoped Classical in
def visit (l : List Stop) (e : ℝ × ℝ) :=
  if eligible p l e.1 ∧ e.2 ≤ keepProb p l e.1 then l ++ [offered p l e.1] else l

def picks (w : Events ℝ) := w.foldl (visit p) []

def pathAt (t : ℝ) (w : Events ℝ) := picks p ((timeSort w).filter (fun e => e.1 ≤ t))

def pathLaw := timedLaw unitBirth (intensityCap p)

instance path_probability : IsProbabilityMeasure (pathLaw p) := timed_probability _ _

theorem picks_append (w : Events ℝ) (e : ℝ × ℝ) :
    picks p (w ++ [e]) = visit p (picks p w) e := by
  simp [picks]

theorem picks_len (w : Events ℝ) : (picks p w).length ≤ k := by
  induction w using List.reverseRecOn with
  | nil => exact Nat.zero_le _
  | append_singleton w e ih =>
    rw [picks_append,visit]
    split
    next h =>
      have hh := stopRank_active p _ _ h.1.2.2
      simp only [List.length_append,List.length_singleton]
      omega
    exact ih

theorem picks_times (w : Events ℝ) (e : Stop) (he : e ∈ picks p w) :
    cutoffTime p < e.time ∧ ∃ a ∈ w, e.time = a.1 := by
  induction w using List.reverseRecOn with
  | nil => cases he
  | append_singleton w a ih =>
    have hh (h : e ∈ picks p w) : cutoffTime p < e.time ∧
        ∃ b ∈ w ++ [a], e.time = b.1 := by
      obtain ⟨hc,b,hb,hz⟩ := ih h
      exact ⟨hc,b,List.mem_append_left _ hb,hz⟩
    rw [picks_append,visit] at he
    split at he
    next h =>
      rcases List.mem_append.mp he with h' | h'
      · exact hh h'
      rw [List.mem_singleton.mp h',(offered_eq p h.1).1]
      exact ⟨h.1.1,a,by simp,rfl⟩
    exact hh he

theorem picks_order (w : Events ℝ) (hw : w.Pairwise dated) :
    Chronological (picks p w) := by
  induction w using List.reverseRecOn with
  | nil => exact List.Pairwise.nil
  | append_singleton w a ih =>
    obtain ⟨hs,_,ha⟩ := List.pairwise_append.mp hw
    rw [picks_append,visit]
    split
    next h =>
      refine List.pairwise_append.mpr ⟨ih hs,by simp,?_⟩
      intro e he b hb
      obtain ⟨_,u,hu,ht⟩ := picks_times p w e he
      rw [ht,List.mem_singleton.mp hb,(offered_eq p h.1).1]
      exact ha u hu a (List.mem_singleton_self _)
    exact ih hs


end
end Secretary.RankStop
