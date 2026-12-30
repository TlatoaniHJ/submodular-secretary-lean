import Secretary.MixCalendar
import Secretary.MixRules
import Secretary.RefinedWitness

/-! One branch supplies the seed law, the actual query policy, its
call bound and its simultaneous profile estimates. -/
open Finset SubmodularSecretary MeasureTheory
namespace Secretary.RankStop
noncomputable section
open Profiles
variable {n k : ℕ}


structure Branch (n k : ℕ) (s : Scores) where
  Seed : Type
  ms : MeasurableSpace Seed
  law : @Measure Seed ms
  probability : @IsProbabilityMeasure Seed ms law
  policy : Beyond.QueryPolicy Seed n
  admissible : @Admissible Seed ms n law policy.toPolicy k
  calls : ∀ f seed π, Beyond.queryCount policy k f seed π ≤ Budget.limit n k
  rate : Rate
  guarantee : @Profiles.Guarantee n Seed ms k 24 law policy rate
  lower : ∀ u a v, valid k 24 u a v → scoreRate s u a v ≤ rate u a v

def branchFor (n : ℕ) (hk : 3 ≤ k) (h100 : k < 100) (r : MixRule) :
    Branch n k (ruleScores k r) := by
  cases r with
  | calendar grid =>
    let p := mixPlan k grid
    refine ⟨_,inferInstance,Residual.birthLaw n,inferInstance,Budget.traced (treePolicy p n),
      ?_,?_,planRate p,plan_guarantee 24 p (by omega) (by decide),calendarScores_lower p hk⟩
    · rw [Budget.traced_policy]
      exact tree_admissible p
    · intro f s π
      rw [Budget.trace_count,Budget.limit,ite_eq_left h100]
      exact tree_calls p f s π
  | sample b t =>
    let p := percent (min 100 t)
    have ht := min_le_left 100 t
    have hp := percent_range ht
    refine ⟨_,inferInstance,sampleLaw p n,sampleLaw_probability p hp n,
      Budget.traced (sampleTree b k n),?_,?_,_,sampleScores_guarantee n k b _ ht,
      fun _ _ _ _ => le_rfl⟩
    · rw [Budget.traced_policy]
      exact sample_admissible b k p hp
    · intro f s π
      rw [Budget.trace_count,sample_queries,Budget.limit,ite_eq_left h100]
      exact Nat.add_le_add_right (Nat.mul_le_mul_right n (by omega)) _

def lotteryWeight (L : Lottery) (i : Fin 3) := ((L i).2:ℝ)/1000000

theorem lottery_probability (L : Lottery) (h : mixPass k L = true) :
    ∑ i, lotteryWeight L i = 1 := by
  have ht := (Bool.and_eq_true _ _).mp h |>.1
  have hw : (L 0).2 + (L 1).2 + (L 2).2 = 1000000 := eq_of_beq ht
  simp only [Fin.sum_univ_three,lotteryWeight,← add_div,← Nat.cast_add,hw]
  norm_num

theorem lottery_lower (L : Lottery) (h : mixPass k L = true)
    (u a v : ℕ) (hv : valid k 24 u a v) :
    0.32337 ≤ ∑ i, lotteryWeight L i * scoreRate (ruleScores k (L i).1) u a v := by
  obtain ⟨hu,hua,ha,hv⟩ := hv
  simp only [mixPass,Bool.and_eq_true,List.all_eq_true,List.mem_finRange,
    forall_const,decide_eq_true_eq] at h
  have ht := h.2 ⟨a-1,by omega⟩ ⟨u-1,by dsimp; omega⟩ ⟨v,by omega⟩
  dsimp only at ht
  rw [Nat.sub_add_cancel hu,Nat.sub_add_cancel (hu.trans hua)] at ht
  have hs := Nat.cast_le (α := ℝ) |>.mpr ht
  simp only [Fin.sum_univ_three,lotteryWeight,scoreRate,units]
  norm_num [mixQ] at hs ⊢
  linarith only [hs]

theorem lottery_witness (n : ℕ) (hk : 3 ≤ k) (h100 : k < 100) (L : Lottery)
    (h : mixPass k L = true) : Nonempty (Budget.Witness n k True) := by
  let b := fun i => branchFor n hk h100 (L i).1
  let ms : ∀ i, MeasurableSpace (b i).Seed := fun i => (b i).ms
  have hw (i : Fin 3) : 0 ≤ lotteryWeight L i := by unfold lotteryWeight; positivity
  apply mixture_witness (Ω := fun i => (b i).Seed) (cap := 24) (by omega)
    (fun i => (b i).policy) (fun i => (b i).law) (lotteryWeight L) (fun i => (b i).rate)
    hw (lottery_probability L h) (fun i => (b i).probability) (fun i => (b i).admissible)
    (fun i => (b i).guarantee) (fun i => (b i).calls)
  intro u a v hv
  apply (lottery_lower L h u a v hv).trans
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ((b i).lower u a v hv) (hw i)

end
end Secretary.RankStop
