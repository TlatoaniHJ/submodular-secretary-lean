import Secretary.RingPotential
import Secretary.RankChange

/-! Only nominees in the span of the high elements incur a contraction
loss. Their total charge is bounded by the residual rank. -/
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

variable (H G : Items n → Items n)

def poolRank (q : State n) (T : Items n) : ℝ :=
  (M.rank (q.1 ∪ pool H G q T) : ℝ) - q.1.card

theorem toll_sum {S : Items n} {q : State n} (hq : Valid M q) (hs : q.1 ⊆ S) (T : Items n) :
    ∑ i, toll M f H G q S T i ≤ poolRank M H G q T := by
  let B := (choices M f S q).filter (spanned M H G q T)
  have he : ∑ i, toll M f H G q S T i = (B.card : ℝ) := by
    have hb : B = Finset.univ.filter (fun i => i ∈ choices M f S q ∧ spanned M H G q T i) := by
      ext i
      simp [B]
    rw [hb]
    simp only [toll,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
  obtain ⟨hx,hg,_⟩ := Arrival.nominee_basis M S q.1 S (fun i => f (insert i q.2))
    hs Finset.Subset.rfl hq.2
  have hb : B ⊆ choices M f S q := Finset.filter_subset _ _
  have hd : Disjoint q.1 B :=
    Finset.disjoint_left.mpr fun _ hi hj => (Finset.mem_sdiff.mp (hx (hb hj))).2 hi
  have hi := M.hereditary (Finset.union_subset_union (Finset.Subset.refl q.1) hb) hg.2.1
  have hc : (q.1 ∪ B).card ≤ M.rank (q.1 ∪ pool H G q T) := by
    apply Payments.spanned_count M _ _ hi
    intro i h
    rcases Finset.mem_union.mp h with ha|ha
    · exact congrArg M.rank (Finset.insert_eq_of_mem (Finset.mem_union_left _ ha))
    exact (Finset.mem_filter.mp ha).2
  rw [Finset.card_union_of_disjoint hd,add_comm] at hc
  rw [he,poolRank,le_sub_iff_add_le]
  exact_mod_cast hc

variable (d : Fin n → ℝ)

theorem poolRank_eq (hd : ∀ i, 0 ≤ d i) (v : ℝ) {q : State n} (hq : Valid M q) (T : Items n) :
    poolRank M (exteriors f d v) (owners f d v) q T = (rank M f 0 T q v : ℝ) := by
  have he : q.1 ∪ pool (exteriors f d v) (owners f d v) q T =
      q.1 ∪ high f 0 q.2 (T \ q.1) v := by
    ext i
    simp only [pool,exteriors,owners,high,Finset.mem_union,Finset.mem_inter,Finset.mem_sdiff,
      Finset.mem_filter,Finset.mem_univ,true_and,Set.mem_Ioc,Pi.zero_apply,le_min_iff]
    by_cases hi : i ∈ q.1
    · simp [hi]
    by_cases ht : i ∈ T
    · simp only [hi,ht,false_or,not_false_eq_true,true_and,and_true]
      have := hd i
      rcases lt_or_ge (d i) v with h|h
      · simp [h,h.not_ge,this.trans_lt h]
      simp [h,h.not_gt]
    simp [ht,hi]
  rw [poolRank,he,rank,Nat.cast_sub (M.rank_lower _ _ hq.2 Finset.subset_union_left)]

structure BandConditions : Prop where
  exterior : Antitone H
  owner : Antitone G
  indep : M.indep (G ∅) = true
  spent_owner : ∀ l, Disjoint (runList M f l).1 (G (runList M f l).2)

variable {f d}

theorem band_conditions {O : Items n} (hf : Submodular f) (hd : Caps f O d)
    (ho : M.indep O = true) (v : ℝ) :
    BandConditions M f (exteriors f d v) (owners f d v) := by
  refine ⟨?_,?_,initial_owners M f hd ho v,?_⟩
  · intro A B h i hi
    obtain ⟨hm,hl,hv⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨hm,hl,hv.trans (gain_mono hf h i)⟩
  · intro A B h i hi
    obtain ⟨hm,hl,hv⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨hm,hl,hv.trans (min_le_min le_rfl (gain_mono hf h i))⟩
  intro l
  apply Finset.disjoint_left.mpr
  intro i hi hj
  obtain ⟨_,hp,hv⟩ := Finset.mem_filter.mp hj
  exact hp.not_ge ((hv.trans (min_le_right _ _)).trans_eq (spent M hf l i hi))

end
end Secretary.General.Forecast.Rings
