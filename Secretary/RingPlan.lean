import Secretary.RingGains

/-! The schedule of all rings, including those of currently hidden labels.
The visible schedule is obtained by filtering it. -/
open Set MeasureTheory ProbabilityTheory
open scoped NNReal
namespace Secretary.General.Forecast.Rings
open Combination Enclosure.Program
noncomputable section

open SubmodularSecretary
open scoped Classical ENNReal
variable {n : ℕ}

def lit (z : Seeds n) : Seeds n := fun i => (start,(z i).2)

def plan (s : ℝ) (z : Seeds n) := schedule s (lit z)

theorem lit_meas : Measurable (@lit n) :=
  Measurable.of_eval fun i => measurable_const.prodMk
    (show Measurable (fun z : Seeds n => z i) from measurable_pi_apply i).snd

theorem plan_meas (s : ℝ) : Measurable (@plan n s) := (schedule_meas s).comp lit_meas

theorem lit_remove (z : Seeds n) (a : Slot n) :
    remove a.1 a.2 (lit z) = lit (remove a.1 a.2 z) := by
  funext i
  by_cases h : i = a.1 <;> simp [lit,remove,h]

variable {s t : ℝ} {a b : Slot n} {z : Seeds n}

theorem lit_fresh (hz : Fresh z) : Fresh (lit z) := by
  intro a ha b
  rw [lit_remove]
  exact hz a ha b

theorem mem_plan : a ∈ plan s z ↔ validSlot z a ∧ time z a ∈ Ioc start s := by
  rw [plan,mem_schedule]
  exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,(hor_range h.2.1.le).1,h.2⟩⟩

theorem plan_prefix (z : Seeds n) (h : s ≤ t) : plan s z <+: plan t z :=
  schedule_prefix (lit z) h

theorem plan_nodup (s : ℝ) (z : Seeds n) : (plan s z).Nodup := schedule_nodup _ _

theorem plan_order (s : ℝ) (z : Seeds n) : (plan s z).Pairwise (earlier z) :=
  chronological _ (lit z)

theorem plan_lift (ha : validSlot z a) :
    b ∈ plan s (remove a.1 a.2 z) ↔ liftSlot a b ∈ plan s z := by
  rw [plan,← lit_remove]
  exact lift_mem (z:=lit z) ha

theorem plan_remove (hz : Fresh z) {l r : List (Slot n)}
    (hl : plan s z = l ++ a :: r) :
    (plan (time z a) (remove a.1 a.2 z)).map (liftSlot a) = l := by
  rw [plan,← lit_remove]
  exact prefix_remove (lit_fresh hz) hl

/-- All rings up to the observation time s have occurred by u. -/
def closedAt (s u : ℝ) (z : Seeds n) := ∀ a ∈ plan s z, time z a ≤ u

theorem closedAt_meas (s : ℝ) :
    MeasurableSet {p : Seeds n × ℝ | closedAt s p.2 p.1} := by
  unfold closedAt
  rw [ofPred_forall]
  refine MeasurableSet.iInter fun a => MeasurableSet.imp ?_
    (measurableSet_le ((time_meas a).comp measurable_fst) measurable_snd)
  exact ((plan_meas s).comp measurable_fst) (Set.to_countable
    {l : List (Slot n) | a ∈ l}).measurableSet

theorem closedAt_eq (h : t ≤ s) (hc : closedAt s t z) : plan t z = plan s z := by
  have hp := plan_prefix z h
  have hs : ∀ a ∈ plan s z, a ∈ plan t z := fun a ha =>
    mem_plan.mpr ⟨(mem_plan.mp ha).1,(mem_plan.mp ha).2.1,hc a ha⟩
  obtain ⟨r,he⟩ := hp
  have hn := plan_nodup s z
  rw [← he,List.nodup_append] at hn
  cases r with
  | nil => simpa using he
  | cons a r =>
    have ha : a ∈ plan s z := by rw [← he]; simp
    exact (hn.2.2 a (hs a ha) a (by simp) rfl).elim

theorem closedAt_remove (hz : Fresh z) {l r : List (Slot n)}
    (hl : plan s z = l ++ a :: r) :
    closedAt s (time z a) (remove a.1 a.2 z) ↔ r = [] := by
  have ha : a ∈ plan s z := by rw [hl]; simp
  have hv := (mem_plan.mp ha).1
  constructor
  · intro hc
    have he := closedAt_eq (mem_plan.mp ha).2.2 hc
    have hp := plan_remove hz hl
    rw [he] at hp
    have hn := plan_nodup s z
    rw [hl,List.nodup_append] at hn
    cases r with
    | nil => rfl
    | cons b r =>
      have hb : b ≠ a := fun h =>
        (List.nodup_cons.mp hn.2.1).1 (by simp [h])
      obtain ⟨c,rfl⟩ := lift_preimage hb
      have hm : liftSlot a c ∈ plan s z := by rw [hl]; simp
      have hmem : liftSlot a c ∈ l := hp ▸ List.mem_map.mpr ⟨c,(plan_lift hv).mpr hm,rfl⟩
      exact (hn.2.2 _ hmem _ (by simp) rfl).elim
  rintro rfl b hb
  have he := (plan_lift hv).mp hb
  rw [hl,List.mem_append,List.mem_singleton] at he
  have ho := plan_order s z
  rw [hl,List.pairwise_append] at ho
  rw [lift_time (a:=a) (b:=b) (mem_plan.mp hb).1]
  exact ho.2.2 _ (he.resolve_right (lift_ne _ _)) _ (by simp)

end
end Secretary.General.Forecast.Rings
