import Secretary.RingPlan

/-! A discrete record of the visible sets and the marks of all clocks. -/
open Set MeasureTheory ProbabilityTheory
open scoped NNReal
namespace Secretary.General.Forecast.Rings
open Combination Enclosure.Program
noncomputable section

open SubmodularSecretary
open scoped Classical ENNReal
variable {n : ℕ}

abbrev Record (n : ℕ) := List (Items n × Fin n)

def marks (z : Seeds n) (l : List (Slot n)) : Record n :=
  l.map (fun a => (shown z (time z a),a.1))

def record (s : ℝ) (z : Seeds n) := marks z (plan s z)

theorem marks_meas (l : List (Slot n)) : Measurable (fun z : Seeds n => marks z l) := by
  induction l with
  | nil => exact measurable_const
  | cons a l ih =>
    exact (measurable_of_countable fun p : Items n × Record n => (p.1,a.1) :: p.2).comp
      ((shown_meas (time_meas a)).prodMk ih)

theorem record_meas (s : ℝ) : Measurable (@record n s) :=
  along (f:=marks) (plan_meas s) marks_meas

variable {z : Seeds n} {s u : ℝ} {a : Slot n} {k : ℕ}

theorem marks_remove (hz : Fresh z) {l : List (Slot n)} (hl : plan s z = l ++ [a]) :
    record s (remove a.1 a.2 z) = marks z l := by
  have ha : a ∈ plan s z := by rw [hl]; simp
  have hc := closedAt_eq (mem_plan.mp ha).2.2 ((closedAt_remove hz hl).mpr rfl)
  rw [record,← hc,← plan_remove hz hl,marks,marks,List.map_map]
  apply List.map_congr_left
  intro b hb
  simp only [Function.comp_apply,lift_time (a:=a) (b:=b) (mem_plan.mp hb).1]
  have he (t : ℝ) : shown (remove a.1 a.2 z) t = shown z t := by
    ext i
    rw [shown_mem,shown_mem,remove_birth]
  rw [he]
  rfl

def slice (s u : ℝ) (k : ℕ) (F : Seeds n → Record n → ℝ≥0∞) (z : Seeds n) :=
  if closedAt s u z ∧ (plan s z).length = k then F z (record s z) else 0

/-- The readout may use the births and all clock points strictly after s. -/
structure Readout (s : ℝ) (F : Seeds n → Record n → ℝ≥0∞) : Prop where
  meas : ∀ l, Measurable (fun z => F z l)
  stable : ∀ (z : Seeds n) (a : Slot n), validSlot z a → time z a ≤ s →
    F (remove a.1 a.2 z) = F z

def lastMark (s u : ℝ) (k : ℕ) (F : Seeds n → Record n → ℝ≥0∞)
    (i : Fin n) (z : Seeds n) (y : ℝ) :=
  if y ∈ Ioc start s ∧ y ≤ u then
    slice s y k (fun w l => F w (l ++ [(shown w y,i)])) z else 0

variable {F : Seeds n → Record n → ℝ≥0∞}

theorem lastMark_meas (s : ℝ) (h : Readout s F) (u : ℝ) (k : ℕ) (i : Fin n) :
    Measurable (Function.uncurry (lastMark s u k F i)) := by
  have hm : Measurable (fun p : Seeds n × ℝ => F p.1 (record s p.1 ++ [(shown p.1 p.2,i)])) := by
    exact along (f:=fun p l => F p.1 l)
      ((measurable_of_countable (fun a : Record n × Items n => a.1 ++ [(a.2,i)])).comp
        (((record_meas s).comp measurable_fst).prodMk shown_joint))
      (fun l => (h.meas l).comp measurable_fst)
  exact Measurable.ite ((measurableSet_Ioc.preimage measurable_snd).inter
    (measurableSet_le measurable_snd measurable_const))
    (Measurable.ite ((closedAt_meas s).inter (measurableSet_eq_fun
      ((measurable_of_countable List.length).comp ((plan_meas s).comp measurable_fst))
      measurable_const)) hm measurable_const) measurable_const

theorem lastMark_value (h : Readout s F) (hz : Fresh z) {l : List (Slot n)}
    (hl : plan s z = l ++ [a]) :
    lastMark s u k F a.1 (remove a.1 a.2 z) (time z a) = slice s u (k+1) F z := by
  have ha : a ∈ plan s z := by rw [hl]; simp
  have ht := (mem_plan.mp ha).2
  have he : closedAt s u z ↔ time z a ≤ u := by
    refine ⟨fun hc => hc _ ha,fun hu b hb => ?_⟩
    have ho := plan_order s z
    rw [hl,List.pairwise_append] at ho
    rw [hl,List.mem_append,List.mem_singleton] at hb
    rcases hb with h|rfl
    · exact le_trans (ho.2.2 b h a (by simp)) hu
    exact hu
  have hc := (closedAt_remove hz hl).mpr rfl
  have hr := marks_remove hz hl
  have hn : (plan s (remove a.1 a.2 z)).length = l.length := by
    simpa only [record,marks,List.length_map] using congrArg List.length hr
  have hs : shown (remove a.1 a.2 z) (time z a) = shown z (time z a) := by
    ext i
    rw [shown_mem,shown_mem,remove_birth]
  have hm : record s z = marks z l ++ [(shown z (time z a),a.1)] := by
    rw [record,hl,marks,List.map_append]; rfl
  by_cases hu : time z a ≤ u <;> simp only [lastMark,ht,hu,slice,he,hc,hr,hn,hs,hm,hl,
    List.length_append,List.length_singleton,Nat.add_right_cancel_iff,h.stable z a (mem_plan.mp ha).1 ht.2,true_and,
    false_and,↓reduceIte]

theorem lastMark_zero (hv : validSlot z a) (hz : Fresh z) (hn : ∀ l, plan s z ≠ l ++ [a]) :
    lastMark s u k F a.1 (remove a.1 a.2 z) (time z a) = 0 := by
  unfold lastMark
  split
  next ht =>
    have ha : a ∈ plan s z := mem_plan.mpr ⟨hv,ht.1⟩
    obtain ⟨l,r,hl,_⟩ := List.eq_append_cons_of_mem ha
    have hnc : ¬closedAt s (time z a) (remove a.1 a.2 z) := by
      intro hc
      obtain rfl := (closedAt_remove hz hl).mp hc
      exact hn l hl
    simp [slice,hnc]
  rfl

theorem lastMark_sum (s : ℝ) (h : Readout s F) (hz : Fresh z) (u : ℝ) (k : ℕ) :
    slice s u (k+1) F z = ∑ i, markedSum i (lastMark s u k F i) z := by
  let T := fun i : Fin n => (Finset.range (z i).2.1).image (Prod.mk i)
  let g := fun a : Slot n => lastMark s u k F a.1 (remove a.1 a.2 z) (time z a)
  have hm (a : Slot n) : a ∈ Finset.univ.biUnion T ↔ validSlot z a := by
    rcases a with ⟨i,j⟩
    simp [T,validSlot]
  have hd : (↑(Finset.univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint T := by
    intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro a ha hb
    obtain ⟨_,_,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨_,_,he⟩ := Finset.mem_image.mp hb
    exact hij (Prod.mk.inj he).1.symm
  trans ∑ a ∈ Finset.univ.biUnion T, g a
  · cases hl : plan s z using List.reverseRecOn with
    | nil =>
      rw [Finset.sum_eq_zero]
      · simp [slice,hl]
      intro a ha
      exact lastMark_zero ((hm a).mp ha) hz (fun l => by simp [hl])
    | append_singleton l a =>
      have ha : a ∈ plan s z := by rw [hl]; simp
      rw [Finset.sum_eq_single a]
      · exact (lastMark_value h hz hl).symm
      · intro b hb hb'
        apply lastMark_zero ((hm b).mp hb) hz
        intro r hr
        exact hb' (List.append_inj_right' (hr.symm.trans hl) (by simp) |>
          List.singleton_inj.mp)
      exact fun hh => (hh ((hm a).mpr (mem_plan.mp ha).1)).elim
  rw [Finset.sum_biUnion hd]
  exact Finset.sum_congr rfl fun i _ =>
    Finset.sum_image (fun _ _ _ _ h => (Prod.mk.inj h).2)

end
end Secretary.General.Forecast.Rings
