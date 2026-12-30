import Secretary.RingLogInsertion

/-! On any distinct-label prefix the logged times occur in the
order of the private sorted clocks. No assumption on the draws is
needed, even in the presence of ties. -/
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


def cacheAfter (u : Draws n) (xs : List (Fin n)) : Data n :=
  ((General.algorithm n).run M f u xs).memory

variable {M f} (hn : Nonnegative f) (hf : Submodular f) (u : Draws n)

theorem cache_clocks_snoc (hn : Nonnegative f) (hf : Submodular f)
    {xs : List (Fin n)} (hx : xs.Nodup) (e : Fin n) :
    (cacheAfter M f u (xs ++ [e])).clocks = (cacheAfter M f u xs).clocks.tail := by
  let s := (General.algorithm n).run M f u xs
  obtain ⟨_,h⟩ := execution_sound M f hn hf u xs hx
  let a := reply f s.memory s.seen s.accepted e
  let r := (((General.step s.memory (insert e s.seen) s.accepted e).next a).run
    M (insert e s.seen)).1
  unfold cacheAfter
  rw [Rule.snoc (General.algorithm n) M f u xs e]
  change r.1.clocks = (cacheAfter M f u xs).clocks.tail
  obtain ⟨b,y,hy,_⟩ := h.step_save (e:=e) a
  rw [show r = _ from hy]
  rfl

theorem program_clock_sublist (hn : Nonnegative f) (hf : Submodular f)
    {xs : List (Fin n)} (hx : xs.Nodup) :
    let c := (cacheAfter M f u xs).clocks
    c.length + xs.length = n ∧
      ((programLog M f u xs).map Prod.fst ++ c).Sublist (Arrival.init u.1 (f ∅)).clocks := by
  induction xs using List.reverseRecOn with
  | nil =>
    change (Arrival.init u.1 (f ∅)).clocks.length + 0 = n ∧ _
    constructor
    · simp [Arrival.init]
    · simp only [programLog,List.reverseRecOn_nil,List.map_nil,List.nil_append]
      exact List.Sublist.refl _
  | append_singleton xs e ih =>
    have hlen := hx.length_le_card
    simp only [List.length_append,List.length_singleton,Fintype.card_fin] at hlen
    have hx' := (List.nodup_append.mp hx).1
    obtain ⟨hc,hs⟩ := ih hx'
    dsimp only
    rw [cache_clocks_snoc u hn hf hx']
    constructor
    · rw [List.length_tail,List.length_append,List.length_singleton]
      omega
    · refine List.Sublist.trans ?_ hs
      rw [programLog_snoc]
      split
      · change (((programLog M f u xs) ++ [((cacheAfter M f u xs).clocks.headD 1,e)]).map
          Prod.fst ++ _).Sublist _
        cases heq : (cacheAfter M f u xs).clocks with
        | nil => rw [heq,List.length_nil] at hc; omega
        | cons y ys => simp
      · exact (List.tail_sublist _).append_left _

theorem program_clock_order (hn : Nonnegative f) (hf : Submodular f)
    {xs : List (Fin n)} (hx : xs.Nodup) :
    InOrder (programLog M f u xs) ∧
      ∀ p ∈ programLog M f u xs, ∀ t ∈ (cacheAfter M f u xs).clocks, p.1 ≤ t := by
  have h : (Arrival.init u.1 (f ∅)).clocks.Pairwise (· ≤ ·) := by
    simpa only [Arrival.init,decide_eq_true_eq] using
      List.pairwise_mergeSort (le:=fun a b : ℝ => decide (a ≤ b))
        (by simp only [decide_eq_true_eq]; exact fun _ _ _ => le_trans)
        (by simp only [Bool.or_eq_true,decide_eq_true_eq]; exact le_total)
        ((List.finRange n).map fun i => u.1 (i,.inr 0))
  obtain ⟨ho,_,ht⟩ := List.pairwise_append.mp
    (h.sublist (program_clock_sublist (M:=M) u hn hf hx).2)
  exact ⟨List.pairwise_map.mp ho,fun p hp => ht p.1 (List.mem_map_of_mem hp)⟩

end
end Secretary.General.Forecast.Rings
