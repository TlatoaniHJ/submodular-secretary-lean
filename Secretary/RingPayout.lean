import Secretary.RingAward

/-! Sum of the marked contributions along a realization of the clocks. -/
open Set MeasureTheory ProbabilityTheory
open scoped NNReal
namespace Secretary.General.Forecast.Rings
open Combination Enclosure.Program
noncomputable section

open SubmodularSecretary
variable {n : ℕ} (M : Constraint n) (f : Objective n) (d : Fin n → ℝ)

def pay (s : ℝ) (z : Seeds n) (a : Slot n) :=
  cut M f d a.1 s (remove a.1 a.2 z) (time z a)

def payout (i : Fin n) (s : ℝ) (z : Seeds n) :=
  ∑ j ∈ Finset.range (z i).2.1, pay M f d s z (i,j)

variable {s : ℝ} {z : Seeds n} {a : Slot n}

theorem pay_outside (hs : s ≤ 1) (hv : validSlot z a) (ha : a ∉ schedule s z) :
    pay M f d s z a = 0 := by
  unfold pay cut
  split
  next ht =>
    rw [instant,stateAt_eq M f _ (ht.2.trans hs)]
    obtain ⟨hq,hS⟩ := replay_valid M f (time z a) (remove a.1 a.2 z)
    apply award_hidden M f d hq hS
    rw [shown_mem,remove_birth]
    exact fun h => ha (mem_schedule.mpr ⟨hv,h,ht⟩)
  rfl

theorem pay_at (hd : ∀ i, 0 ≤ d i) (hs : s ≤ 1) (hz : Fresh z)
    {l r : List (Slot n)} (hl : schedule s z = l ++ a :: r) :
    let q := l.foldl (step M f z) (∅,∅)
    pay M f d s z a = extra f d q (step M f z q a) a.1 := by
  have ha : a ∈ schedule s z := by rw [hl]; simp
  have ht := (mem_schedule.mp ha).2.2
  have he : shown (remove a.1 a.2 z) (time z a) = shown z (time z a) := by
    ext i
    rw [shown_mem,shown_mem,remove_birth]
  simp only [pay,cut,ht,↓reduceIte,instant,stateAt_eq M f _ (ht.2.trans hs),he,
    replay_remove M f hz hl,award_step M f d hd]

theorem pay_schedule (hd : ∀ i, 0 ≤ d i) (hs : s ≤ 1) (hz : Fresh z)
    (l r : List (Slot n)) (hl : schedule s z = l ++ r) :
    accumulated M f d z (l.foldl (step M f z) (∅,∅)) r =
      ∑ a ∈ r.toFinset, pay M f d s z a := by
  induction r generalizing l with
  | nil => simp [accumulated]
  | cons a r ih =>
    have hn := schedule_nodup s z
    rw [hl] at hn
    have hne : a ∉ r.toFinset := by simpa using (List.nodup_cons.mp hn.of_append_right).1
    have he := ih (l ++ [a]) (by simpa using hl)
    rw [List.foldl_append,List.foldl_cons,List.foldl_nil] at he
    rw [List.toFinset_cons,Finset.sum_insert hne,accumulated,pay_at M f d hd hs hz hl,he]

theorem excess_as_sum (hd : ∀ i, 0 ≤ d i) (hs : s ≤ 1) (hz : Fresh z) :
    excess M f d s z = ∑ i, payout M f d i s z := by
  let T := fun i : Fin n => (Finset.range (z i).2.1).image (Prod.mk i)
  have hm (a : Slot n) : a ∈ Finset.univ.biUnion T ↔ validSlot z a := by
    rcases a with ⟨i,j⟩
    simp [T,validSlot]
  have hd' : (↑(Finset.univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint T := by
    intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro a ha hb
    obtain ⟨_,_,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨_,_,he⟩ := Finset.mem_image.mp hb
    exact hij (Prod.mk.inj he).1.symm
  refine (pay_schedule M f d hd hs hz [] (schedule s z) rfl).trans ?_
  trans ∑ a ∈ Finset.univ.biUnion T, pay M f d s z a
  · refine Finset.sum_subset ?_ ?_
    · intro a ha
      exact (hm a).mpr (mem_schedule.mp (List.mem_toFinset.mp ha)).1
    · intro a ha hb
      exact pay_outside M f d hs ((hm a).mp ha) (fun h => hb (List.mem_toFinset.mpr h))
  rw [Finset.sum_biUnion hd']
  exact Finset.sum_congr rfl fun i _ =>
    Finset.sum_image (fun _ _ _ _ h => (Prod.mk.inj h).2)

theorem payout_meas (i : Fin n) (s : ℝ) : Measurable (payout M f d i s) := by
  have hm : Measurable (fun z : Seeds n => z i) := measurable_pi_apply _
  apply along (a:=fun z : Seeds n => (z i).2.1)
    (f:=fun z k => ∑ j ∈ Finset.range k, pay M f d s z (i,j)) hm.snd.fst
  intro k
  exact Finset.measurable_fun_sum _ fun j _ =>
    (cut_meas M f d i s).comp ((remove_meas i j).prodMk (time_meas (i,j)))

theorem payout_nonneg (i : Fin n) (s : ℝ) (z : Seeds n) :
    0 ≤ payout M f d i s z :=
  Finset.sum_nonneg fun _ _ => cut_nonneg _ _ _ _ _ _ _

theorem payout_int (hn : Normalized f) (hf : Submodular f) (hd : ∀ i, 0 ≤ d i)
    (hs : s ≤ 1) (i : Fin n) : Integrable (payout M f d i s) (joint n) := by
  refine (reward_int M f s).mono' (payout_meas M f d i s).aestronglyMeasurable ?_
  filter_upwards [fresh] with z hz
  rw [Real.norm_of_nonneg (payout_nonneg M f d i s z)]
  have hb : excess M f d s z ≤ reward M f s z := by
    have h := (fold_account M hf hd z (∅,∅) (schedule s z)).2.1
    simpa only [excess,reward,replay,show f ∅ = 0 from hn,sub_zero] using h
  rw [excess_as_sum M f d hd hs hz] at hb
  exact (Finset.single_le_sum (f:=fun j => payout M f d j s z)
    (fun j _ => payout_nonneg M f d j s z) (Finset.mem_univ i)).trans hb

theorem N_marked (hn : Normalized f) (hf : Submodular f) (hd : ∀ i, 0 ≤ d i)
    (hs : s ≤ 1) :
    N M f d s = ∑ i, ∫ y in start..1, speed y * ∫ z, cut M f d i s z y ∂joint n := by
  unfold N
  trans ∫ z, ∑ i, payout M f d i s z ∂joint n
  · exact integral_congr_ae (fresh.mono fun _ hz => excess_as_sum M f d hd hs hz)
  rw [integral_finsetSum _ (fun i _ => payout_int M f d hn hf hd hs i)]
  exact Finset.sum_congr rfl fun i _ =>
    marked_expectation i (cut_meas M f d i s) (cut_nonneg M f d i s) (cut_int M f d i s)

end
end Secretary.General.Forecast.Rings
