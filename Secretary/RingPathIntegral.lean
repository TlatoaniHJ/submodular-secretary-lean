import Secretary.RingSegments

/-! Integrate along a replay with finitely many jumps. At each mark
the old state is the replay with that mark removed. -/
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

variable (O : Items n) (t : ℝ) (z : Seeds n)

abbrev PathValue (n : ℕ) := State n → Items n → ℝ → ℝ

def alongPath (W : PathValue n) (s : ℝ) := W (replay M f s z) (options O s t z) s

def pathDrop (W : PathValue n) (a : Slot n) :=
  let y := time z a
  W (replay M f y (remove a.1 a.2 z)) (insert a.1 (options O y t z)) y -
    alongPath M f O t z W y

variable {s u v t : ℝ} {z : Seeds n} {W D : PathValue n}

def SegmentLaw (M : Constraint n) (W D : PathValue n) (u : ℝ) :=
  ∀ q, Valid M q → ∀ U a b, start ≤ a → a ≤ b → b ≤ u →
    IntervalIntegrable (D q U) volume a b ∧ (∫ x in a..b, D q U x) = W q U b - W q U a

theorem path_segment (hd : SegmentLaw M W D u)
    (hs : start ≤ s) (hv : s ≤ v) (hu : v ≤ u) (ht : u ≤ t)
    (he : ∀ x ∈ Ico s v, schedule x z = schedule s z) :
    IntervalIntegrable (alongPath M f O t z D) volume s v ∧
      alongPath M f O t z W s + (∫ x in s..v, alongPath M f O t z D x) =
        W (replay M f s z) (options O s t z) v := by
  obtain ⟨hi,hh⟩ := hd _ (replay_valid M f s z).1 (options O s t z) _ _ hs hv hu
  have he' : alongPath M f O t z D =ᵐ[volume.restrict (uIoc s v)]
      D (replay M f s z) (options O s t z) := by
    rw [uIoc_of_le hv,← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    obtain ⟨h₁,h₂⟩ := options_segment M f O hs hv (hu.trans ht) he x hx
    rw [alongPath,h₁,h₂]
  refine ⟨hi.congr_ae he'.symm,?_⟩
  rw [intervalIntegral.integral_congr_ae_restrict he',hh,alongPath,add_sub_cancel]

theorem path_integral (hd : SegmentLaw M W D u) (hz : Fresh z) (hs : start ≤ s)
    (hu : s ≤ u) (ht : u ≤ t) {l : List (Slot n)} (hl : schedule u z = schedule s z ++ l) :
    IntervalIntegrable (alongPath M f O t z D) volume s u ∧
      alongPath M f O t z W s + (∫ x in s..u, alongPath M f O t z D x) =
        alongPath M f O t z W u + ∑ a ∈ l.toFinset, pathDrop M f O t z W a := by
  induction l generalizing s with
  | nil =>
    rw [List.append_nil] at hl
    have h (x) (hx : x ∈ Ico s u) : schedule x z = schedule s z :=
      schedule_cut hx.2.le (r:=[]) (by simpa using hl)
        (fun _ hb => (mem_schedule.mp hb).2.2.2.trans hx.1) (by simp)
    obtain ⟨hi,hh⟩ := path_segment M f O hd hs hu le_rfl ht h
    refine ⟨hi,?_⟩
    rw [hh]
    simp [alongPath,replay,hl,options_same O (hs.trans hu) hs (hu.trans ht) hl]
  | cons a l ih =>
    obtain ⟨ha,hb,hc,he⟩ := schedule_next hz hl
    obtain ⟨hi,h₁⟩ := path_segment M f O hd hs ha.le hb ht he
    obtain ⟨hj,h₂⟩ := ih (hs.trans ha.le) hb (by rw [hc,hl]; simp)
    have hn := schedule_nodup u z
    rw [hl,List.nodup_append] at hn
    have hne : a ∉ l.toFinset := by simpa using (List.nodup_cons.mp hn.2.1).1
    refine ⟨hi.trans hj,?_⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals hi hj,← add_assoc,h₁,
      options_next O hs hz ht hl,List.toFinset_cons,Finset.sum_insert hne]
    rw [pathDrop]
    rw [replay_remove M f hz hl,replay]
    linarith only [h₂]

end
end Secretary.General.Forecast.Rings
