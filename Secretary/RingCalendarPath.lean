import Secretary.RingCalendarOrder

/-! Decompose changes of a bounded observation along a fixed calendar
into a sum of decisions and an integral of the refresh drift. -/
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

open Master.History (events calendar_sum)
variable (e : Fin n) (t : ℝ) (X : FullTest n)

def offer : FullTest n := fun S =>
  if e ∈ S then X S else enter M f S e t (X (insert e S))

def calendarJump (b : RaceRow n) :=
  calendarView M f (Function.update b e 1) t (offer M f e t X) -
    calendarView M f (Function.update b e 1) t X

variable {t X} {a B : ℝ} {b : RaceRow n}

theorem offer_reads (ht : t ≤ 1) (h : Reads B X) : Reads (B+(B+B)) (offer M f e t X) := by
  intro S
  unfold offer
  split
  · have hb := (norm_nonneg _).trans ((h S).2 0 [])
    exact ⟨(h S).1, fun _ _ => ((h S).2 _ _).trans (le_add_of_nonneg_right (add_nonneg hb hb))⟩
  next he => exact enter_obs M f he ht (h _)

theorem calendar_after (hd : Function.Injective b) (ha : start ≤ a)
    (he : a < b e) (ht : b e < 1) (hg : ∀ i, ¬ (a < b i ∧ b i < b e)) (X : FullTest n) :
    calendarView M f b (b e) X =
      calendarView M f (Function.update b e 1) (b e) (offer M f e (b e) X) := by
  let xs := agendaTo b a
  have hl := (lastSeen_le b xs a ha (fun i => (agendaTo_mem b a i).mp)).trans_lt he
  have hj : e ∉ xs.toFinset := by simp only [xs,List.mem_toFinset,agendaTo_mem,he.not_ge,not_false_eq_true]
  have hp := ha.trans_lt he
  have hs : lastSeen b (xs ++ [e]) = b e := by
    rw [lastSeen,List.reverseRecOn_concat,max_eq_right hp.le]
  have hn := Nat.zero_lt_of_lt e.isLt
  rw [calendar_before M f hd he ht hg,calendar_paused,agendaTo_event hd he hg]
  change paused M f b (xs ++ [e]) _ _ = paused M f b xs _ _
  rw [paused,hs,show (xs ++ [e]).toFinset = insert e xs.toFinset by simp,paused,
    schedule_snoc,onArrival,ite_eq_right hp.not_ge,offer,ite_eq_right hj]
  simp only [finish,dite_eq_left hn,ite_eq_left hl,lt_self_iff_false,ite_false]
  rw [waitTest_label M f _ e ⟨0,hn⟩ hl.le]

variable {f}

theorem calendar_path (hn : Nonnegative f) (hf : Submodular f)
    (hb : ∀ i, b i ∈ Icc (0:ℝ) 1) (hd : Function.Injective b)
    (ht : t ∈ Ico start 1) (h : Reads B X) :
    calendarView M (zeroed f) b t X - calendarView M (zeroed f) b start X =
      (∑ i ∈ events b start t, calendarJump M (zeroed f) i (b i) X b) +
        ∫ v in start..t, calendarDrift M (zeroed f) b X v := by
  apply Master.History.calendar_sum b (fun v => calendarView M (zeroed f) b v X) _ _ ht.1 hd
    (calendarDrift_int M hn hf hb hd ht.1 h)
  · intro a ha hat hg
    rw [calendar_paused,agenda_gap hat hg]
    exact calendar_gap M hn hf hb hd ha hat h (fun i hi => hg i ⟨hi.1,hi.2.le⟩)
  intro a ha i hi hit hg
  have hi' := hit.trans_lt ht.2
  rw [calendar_after M (zeroed f) i hd ha hi hi' hg,calendarJump,
    calendar_before M (zeroed f) hd hi hi' hg X,← calendar_gap M hn hf hb hd ha hi.le h hg]
  ring

end
end Secretary.General.Forecast.Rings
