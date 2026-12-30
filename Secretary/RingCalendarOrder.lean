import Secretary.RingCalendarGap

/-! The order of a prefix only depends on the clocks of its labels.
In particular a label arriving at t can be delayed to time one to
recover the calendar just before t. -/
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

variable {b c : RaceRow n} {a t : ℝ} {e : Fin n} {xs : List (Fin n)}

theorem agendaTo_sorted (b : RaceRow n) (t : ℝ) :
    (agendaTo b t).Pairwise (fun i j => b i ≤ b j) :=
  List.Pairwise.filter _ (List.pairwise_map.mp (agenda_sorted b))

theorem agendaTo_unique (hd : Function.Injective b) (hx : xs.Nodup)
    (hs : xs.Pairwise (fun i j => b i ≤ b j)) (hm : ∀ i, i ∈ xs ↔ b i ≤ t) :
    agendaTo b t = xs :=
  List.Perm.eq_of_pairwise (fun _ _ _ _ h h' => hd (le_antisymm h h'))
    (agendaTo_sorted b t) hs ((List.perm_ext_iff_of_nodup (agendaTo_nodup b t) hx).mpr
      (fun i => (agendaTo_mem b t i).trans (hm i).symm))

theorem agendaTo_congr (hd : Function.Injective b)
    (hm : ∀ i, c i ≤ t ↔ b i ≤ a) (he : ∀ i, c i ≤ t → c i = b i) :
    agendaTo c t = agendaTo b a := by
  symm
  apply agendaTo_unique hd (agendaTo_nodup c t)
  · refine (agendaTo_sorted c t).imp_of_mem ?_
    intro i j hi hj
    rw [he i ((agendaTo_mem _ _ _).mp hi),he j ((agendaTo_mem _ _ _).mp hj)]
    exact id
  · exact fun i => (agendaTo_mem _ _ _).trans (hm i)

theorem agendaTo_event (hd : Function.Injective b) (he : a < b e)
    (hg : ∀ i, ¬ (a < b i ∧ b i < b e)) :
    agendaTo b (b e) = agendaTo b a ++ [e] := by
  apply agendaTo_unique hd
  · rw [List.nodup_append_comm,List.singleton_append,List.nodup_cons,agendaTo_mem]
    exact ⟨he.not_ge,agendaTo_nodup b a⟩
  · refine List.pairwise_append.mpr ⟨agendaTo_sorted b a,by simp,?_⟩
    intro i hi j hj
    obtain rfl := List.mem_singleton.mp hj
    exact ((agendaTo_mem _ _ _).mp hi).trans he.le
  intro i
  rw [List.mem_append,agendaTo_mem,List.mem_singleton]
  constructor
  · rintro (h|rfl)
    · exact h.trans he.le
    · exact le_rfl
  intro hi
  exact or_iff_not_imp_left.mpr fun h => hd
    (hi.antisymm (le_of_not_gt fun hl => hg i ⟨lt_of_not_ge h,hl⟩))

theorem lastSeen_congr (he : ∀ i ∈ xs, c i = b i) : lastSeen c xs = lastSeen b xs := by
  induction xs using List.reverseRecOn with
  | nil => simp [lastSeen]
  | append_singleton ys i _ =>
    rw [lastSeen,lastSeen,List.reverseRecOn_concat,List.reverseRecOn_concat,he i (by simp)]

theorem scheduleMean_congr (he : ∀ i ∈ xs, c i = b i) :
    scheduleMean M f c xs = scheduleMean M f b xs := by
  induction xs using List.reverseRecOn with
  | nil => simp [scheduleMean]
  | append_singleton ys i ih =>
    have h : ∀ j ∈ ys, c j = b j := fun j hj => he j (by simp [hj])
    funext Y
    rw [schedule_snoc,schedule_snoc,ih h,onArrival,onArrival,he i (by simp),lastSeen_congr h]

theorem calendarView_congr (hd : Function.Injective b)
    (hm : ∀ i, c i ≤ t ↔ b i ≤ a) (he : ∀ i, c i ≤ t → c i = b i) (X : FullTest n) :
    calendarView M f c t X = paused M f b (agendaTo b a) t X := by
  have h : ∀ i ∈ agendaTo b a, c i = b i :=
    fun i hi => he i ((hm i).mpr ((agendaTo_mem _ _ _).mp hi))
  rw [calendar_paused,agendaTo_congr hd hm he,paused,paused,scheduleMean_congr M f h,
    lastSeen_congr h]

theorem calendar_hidden (hd : Function.Injective b) (he : t < b e) (ht : t < 1)
    (X : FullTest n) :
    calendarView M f (Function.update b e 1) t X = calendarView M f b t X := by
  rw [calendar_paused M f b]
  apply calendarView_congr M f hd
  · intro i
    by_cases h : i = e
    · simp [h,ht.not_ge,he.not_ge]
    · simp [Function.update_of_ne h]
  intro i hi
  exact Function.update_of_ne (fun h => ht.not_ge (by simpa [h] using hi)) _ _

theorem calendar_before (hd : Function.Injective b) (he : a < b e) (ht : b e < 1)
    (hg : ∀ i, ¬ (a < b i ∧ b i < b e)) (X : FullTest n) :
    calendarView M f (Function.update b e 1) (b e) X = paused M f b (agendaTo b a) (b e) X := by
  apply calendarView_congr M f hd
  · intro i
    by_cases h : i = e
    · simp [h,ht.not_ge,he.not_ge]
    rw [Function.update_of_ne h]
    exact ⟨fun hi => le_of_not_gt (fun hl => hg i ⟨hl,lt_of_le_of_ne hi (h ∘ @hd _ _)⟩),
      fun hi => hi.trans he.le⟩
  intro i hi
  exact Function.update_of_ne (fun h => ht.not_ge (by simpa [h] using hi)) _ _

end
end Secretary.General.Forecast.Rings
