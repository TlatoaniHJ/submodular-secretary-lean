import Secretary.RingDriftIntegral

/-! Before the switch, the continuous change pays for the mixed
derivatives in the sum of the one-mark losses. -/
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

variable (O : Items n) (d : Fin n → ℝ) (u r : ℝ) (z : Seeds n)
  (q : State n) (T U : Items n) (s : ℝ)

def earlyJump (c : Fin n) :=
  max 0 (earlyWorth M f O d u r z q T (insert c U) s -
    earlyWorth M f O d u r z (purchase M f (shown z s) c q) T U s)

def earlyResidual :=
  ∑ c ∈ choices M f (shown z s) q,
    ∑ i ∈ (O ∩ T).erase c, gapCost f O d U q.2 c (thinProb s u r ∘ z) i

variable {f O d u r q s}

theorem earlyJump_bound (hf : Submodular f) (hd : Caps f O d) (hq : Valid M q)
    (hs : q.1 ⊆ shown z s) (ha : start ≤ s) (h : s ≤ u) (hr : r ∈ Icc (0:ℝ) 1)
    {c : Fin n} (hc : c ∈ choices M f (shown z s) q) :
    earlyJump M f O d u r z q T U s c ≤
      contraction M q.1 (O ∩ T) (thinWeight f O d U q.2 (thinProb s u r ∘ z)) c +
      ((∑ i ∈ (O ∩ T).erase c, gapCost f O d U q.2 c (thinProb s u r ∘ z) i) +
        earlyPair M f O d u r z q T U s c) := by
  have hp : ∀ i, (thinProb s u r ∘ z) i ∈ Icc (0:ℝ) 1 :=
    fun i => thinProb_range ha (ha.trans h) hr (z i)
  have he : (purchase M f (shown z s) c q).1 = insert c q.1 := by simp [purchase,hc]
  have hi := (purchase_valid M f hq hs c).1.2
  rw [he] at hi
  apply max_le
  · exact add_nonneg (contraction_nonneg M _ (fun i => (thin_range hf hd U q.2 hp i).1) hi)
      (add_nonneg (Finset.sum_nonneg fun i _ => gapCost_nonneg U q.2 c hf hd hp i)
        (earlyPair_nonneg M z T U hf hd (ha.trans h) hr q ha h c))
  have h' := thinWorth_step M hf hd hq hs hc U T hp
  have hh : 1 - (thinProb s u r ∘ z) c = (1-r) * survival s u (z c).1 := by
    simp [thinProb,min_eq_left h]
  rw [hh,add_assoc] at h'
  rw [sub_le_iff_le_add',earlyWorth,earlyWorth,he]
  exact h'

theorem earlyJump_zero (hf : Submodular f) (hd : Caps f O d) (hq : Valid M q)
    (ha : start ≤ s) (h : s ≤ u) (hr : r ∈ Icc (0:ℝ) 1) {c : Fin n}
    (hc : c ∉ choices M f (shown z s) q) : earlyJump M f O d u r z q T U s c = 0 := by
  have hp : ∀ i, (thinProb s u r ∘ z) i ∈ Icc (0:ℝ) 1 :=
    fun i => thinProb_range ha (ha.trans h) hr (z i)
  rw [earlyJump,purchase,ite_eq_right hc]
  exact max_eq_left (sub_nonpos.mpr (worth_mono M _ hq.2 (fun i => (thin_range hf hd U q.2 hp i).1)
    (thinWeight_release hf hd hp U q.2 c)))

theorem earlyJump_sum (hf : Submodular f) (hd : Caps f O d) (hq : Valid M q)
    (hs : q.1 ⊆ shown z s) (ha : start ≤ s) (h : s ≤ u) (hr : r ∈ Icc (0:ℝ) 1) :
    speed s * (∑ c, earlyJump M f O d u r z q T U s c) ≤
      speed s * earlyWorth M f O d u r z q T U s +
        speed s * earlyResidual M f O d u r z q T U s + earlyDrift M f O d u r z q T U s := by
  have hp : ∀ i, (thinProb s u r ∘ z) i ∈ Icc (0:ℝ) 1 :=
    fun i => thinProb_range ha (ha.trans h) hr (z i)
  rw [← Finset.sum_subset (Finset.subset_univ (choices M f (shown z s) q))
    (fun _ _ hc => earlyJump_zero M z T U hf hd hq ha h hr hc)]
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun _ hc =>
    earlyJump_bound M z T U hf hd hq hs ha h hr hc)) (speed_positive ha).le).trans ?_
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,mul_add,mul_add,← add_assoc]
  refine add_le_add (add_le_add ?_ le_rfl) (earlyPair_nominees M z T U hf hd hq (ha.trans h) hr ha h hs)
  obtain ⟨hc,hb,_⟩ := Arrival.nominee_basis M (shown z s) q.1 (shown z s) (fun i => f (insert i q.2))
    hs Finset.Subset.rfl hq.2
  have hdis : Disjoint q.1 (choices M f (shown z s) q) :=
    Finset.disjoint_left.mpr fun _ hi hj => (Finset.mem_sdiff.mp (hc hj)).2 hi
  exact mul_le_mul_of_nonneg_left (contraction_sum M (O ∩ T)
    (fun i => (thin_range hf hd U q.2 hp i).1) hdis hb.2.1) (speed_positive ha).le

end
end Secretary.General.Forecast.Rings
