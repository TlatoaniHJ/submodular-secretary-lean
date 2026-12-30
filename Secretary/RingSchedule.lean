import Secretary.RingSample

/-! The chronological list of visible points. Slots are countable indices
into the sampled clocks, so the ordered list has a discrete measurable space. -/
open Set MeasureTheory ProbabilityTheory
open scoped NNReal
namespace Secretary.General.Forecast.Rings
open Combination Enclosure.Program
noncomputable section

open scoped Classical
variable {n : ℕ}

abbrev Slot (n : ℕ) := Fin n × ℕ

scoped instance listSpace (α : Type) [Countable α] : MeasurableSpace (List α) := ⊤

scoped instance listSingles (α : Type) [Countable α] : MeasurableSingletonClass (List α) :=
  ⟨fun _ => trivial⟩

theorem along {α β γ : Type} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    [Countable β] [MeasurableSingletonClass β] {a : α → β} (ha : Measurable a)
    {f : α → β → γ} (hf : ∀ b, Measurable fun x => f x b) :
    Measurable (fun x => f x (a x)) :=
  (measurable_from_prod_countable_left (f:=fun p : α × β => f p.1 p.2) hf).comp
    (measurable_id.prodMk ha)

def time (z : Seeds n) (a : Slot n) := (z a.1).2.2 a.2

theorem time_meas (a : Slot n) : Measurable (fun z : Seeds n => time z a) :=
  (show Measurable (fun z : Seeds n => z a.1) from measurable_pi_apply _).snd.snd.eval

def points (s : ℝ) (z : Seeds n) (i : Fin n) (l : List ℕ) :=
  (l.filter (fun j => decide (time z (i,j) ∈ active (z i).1 start s))).map (Prod.mk i)

def raw (s : ℝ) (z : Seeds n) :=
  (List.finRange n).flatMap fun i => points s z i (List.range (z i).2.1)

def earlier (z : Seeds n) (a b : Slot n) := time z a ≤ time z b

instance (z : Seeds n) : DecidableRel (earlier z) :=
  fun _ _ => inferInstanceAs (Decidable (_ ≤ (_:ℝ)))

def schedule (s : ℝ) (z : Seeds n) := (raw s z).insertionSort (earlier z)

theorem chronological (s : ℝ) (z : Seeds n) : (schedule s z).Pairwise (earlier z) := by
  have : Std.Total (earlier z) := ⟨fun _ _ => le_total _ _⟩
  have : IsTrans (Slot n) (earlier z) := ⟨fun _ _ _ h h' => le_trans h h'⟩
  exact List.pairwise_insertionSort _ _

theorem mem_schedule {s : ℝ} {z : Seeds n} {a : Slot n} :
    a ∈ schedule s z ↔ a.2 < (z a.1).2.1 ∧ time z a ∈ active (z a.1).1 start s := by
  rcases a with ⟨i,j⟩
  simp [schedule,List.mem_insertionSort,raw,points]

theorem points_meas (s : ℝ) (i : Fin n) (l : List ℕ) :
    Measurable (fun z : Seeds n => points s z i l) := by
  induction l with
  | nil => exact measurable_const
  | cons j l ih =>
    have hm : Measurable (fun z : Seeds n => z i) := measurable_pi_apply _
    have ht := time_meas (i,j)
    have hp : MeasurableSet {z : Seeds n | time z (i,j) ∈ active (z i).1 start s} :=
      (measurableSet_le hm.fst (horizon_meas.comp ht)).inter (measurableSet_Ioc.preimage ht)
    have he (z : Seeds n) : points s z i (j::l) =
        if time z (i,j) ∈ active (z i).1 start s then (i,j) :: points s z i l
        else points s z i l := by
      by_cases h : time z (i,j) ∈ active (z i).1 start s <;> simp [points,h]
    simp only [he]
    exact Measurable.ite hp ((measurable_of_countable (List.cons (i,j))).comp ih) ih

theorem raw_meas (s : ℝ) : Measurable (fun z : Seeds n => raw s z) := by
  unfold raw
  induction List.finRange n with
  | nil => exact measurable_const
  | cons i l ih =>
    have hm : Measurable (fun z : Seeds n => z i) := measurable_pi_apply _
    have hp := along (f:=fun z l => points s z i l)
      ((measurable_of_countable List.range).comp hm.snd.fst) (points_meas s i)
    simp only [List.flatMap_cons]
    exact (measurable_of_countable (fun a : List (Slot n) × List (Slot n) =>
      a.1 ++ a.2)).comp (hp.prodMk ih)

theorem insert_meas (a : Slot n) (l : List (Slot n)) :
    Measurable (fun z : Seeds n => l.orderedInsert (earlier z) a) := by
  induction l with
  | nil => exact measurable_const
  | cons b l ih =>
    simp only [List.orderedInsert_cons]
    exact Measurable.ite (measurableSet_le (time_meas a) (time_meas b)) measurable_const
      ((measurable_of_countable (List.cons b)).comp ih)

theorem sort_meas (l : List (Slot n)) :
    Measurable (fun z : Seeds n => l.insertionSort (earlier z)) := by
  induction l with
  | nil => exact measurable_const
  | cons a l ih =>
    exact along (f:=fun z l => l.orderedInsert (earlier z) a) ih (insert_meas a)

theorem schedule_meas (s : ℝ) : Measurable (fun z : Seeds n => schedule s z) :=
  along (f:=fun z l => l.insertionSort (earlier z)) (raw_meas s) sort_meas

variable {z z' : Seeds n} {l : List (Slot n)} {i : Fin n} {s : ℝ}

theorem insert_eq {a : Slot n} (ha : time z a = time z' a)
    (h : ∀ b ∈ l, time z b = time z' b) :
    l.orderedInsert (earlier z) a = l.orderedInsert (earlier z') a := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    have he : earlier z a b ↔ earlier z' a b := by
      unfold earlier
      rw [ha,h b (by simp)]
    simp only [List.orderedInsert_cons,he,
      ih (fun c hc => h c (List.mem_cons_of_mem _ hc))]

theorem sort_eq (h : ∀ b ∈ l, time z b = time z' b) :
    l.insertionSort (earlier z) = l.insertionSort (earlier z') := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have ht (b) (hb : b ∈ l) := h b (List.mem_cons_of_mem a hb)
    change (l.insertionSort (earlier z)).orderedInsert (earlier z) a =
      (l.insertionSort (earlier z')).orderedInsert (earlier z') a
    rw [ih ht]
    exact insert_eq (h a (by simp)) (fun b hb => ht b ((List.mem_insertionSort (earlier z')).mp hb))

def hide (i : Fin n) (z : Seeds n) := Function.update z i ((2:ℝ),0,fun _ => 0)

theorem hide_meas (i : Fin n) : Measurable (hide i) := by
  apply Measurable.of_eval
  intro j
  by_cases h : j = i
  · simp [h,hide]
  · simp only [hide,Function.update_of_ne h]; exact measurable_pi_apply _

theorem slot_ne (hi : horizon s < (z i).1) {a : Slot n} (ha : a ∈ schedule s z) :
    a.1 ≠ i := by
  obtain ⟨_,hb,_,ht⟩ := mem_schedule.mp ha
  intro h
  rw [h] at hb
  exact hi.not_ge (hb.trans (horizon_mono ht))

theorem schedule_hide (hi : horizon s < (z i).1) : schedule s (hide i z) = schedule s z := by
  have he : raw s (hide i z) = raw s z := by
    apply List.flatMap_congr
    intro j _
    by_cases h : j = i
    · subst j
      have hx : ∀ k, time z (i,k) ∉ active (z i).1 start s :=
        fun _ hk => hi.not_ge (hk.1.trans (horizon_mono hk.2.2))
      simp [points,hide,hx]
    · simp only [points,time,hide,Function.update_of_ne h]
      rfl
  unfold schedule
  rw [he]
  apply sort_eq
  intro a ha
  have hx := slot_ne hi (a:=a) (by rw [schedule,List.mem_insertionSort]; exact ha)
  simp [time,hide,hx]

end
end Secretary.General.Forecast.Rings
