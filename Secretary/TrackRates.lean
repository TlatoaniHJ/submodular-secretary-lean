import Secretary.TrackLog
import Secretary.Erasure
import Secretary.OwnerPosterior

/-! The tracking inequalities for every marked history, including the
greedy basis W of high visible exteriors and the sum of virtual rank
changes over all possible buyers. -/
open SubmodularSecretary Finset
namespace Secretary.Payments.Track
open Arrival Residual Calendar Coupling
noncomputable section
variable {n : ℕ} (M : Constraint n) (f : Objective n) (V z : ℝ) (O : List (Fin n))
variable (d : Track n) (U S : Items n)

def pool := high d.A U (exterior f V z M O) f V z
def basis := roster M f d.A (d.A ∪ pool M f V z O d U)

theorem basis_bounds (h : Valid M f V z O d) (ha : d.A ⊆ U) :
    let W := basis M f V z O d U
    let X := exterior f V z M O
    roster M f d.A U ∩ pool M f V z O d U ⊆ W ∧
    W ⊆ d.Z ∩ U ∧ W.card = rank M d.A U X f V z ∧ M.indep (d.A ∪ W) = true := by
  let Y := pool M f V z O d U
  let v := fun i => f (insert i d.A)
  have hy : d.A ∪ Y ⊆ U := union_subset ha ((filter_subset _ _).trans sdiff_subset)
  have ht := nominees_restrict M univ d.A v (subset_union_left : d.A ⊆ d.A ∪ Y)
    hy (subset_univ _) h.indep
  obtain ⟨hw,hb,hc⟩ := nominee_basis M univ d.A (d.A ∪ Y) v subset_union_left
    (subset_univ _) h.indep
  refine ⟨(inter_subset_inter Subset.rfl subset_union_right).trans ht,?_,hc,hb.2.1⟩
  intro i hi
  obtain ⟨hu,hn⟩ := mem_sdiff.mp (hw hi)
  obtain ⟨_,hg⟩ := mem_filter.mp ((mem_union.mp hu).resolve_left hn)
  have hi' := M.hereditary (insert_subset (mem_union_right d.A hi) subset_union_left) hb.2.1
  exact mem_inter.mpr ⟨(h.live i hn hi').2.mpr hg,hy hu⟩

def increase (F : Track n → Items n → ℝ) :=
  ∑ i ∈ roster M f d.A U, (F (move M f V z O d i) S - F d S)

def gains := ∑ i ∈ roster M f d.A U, transfer M d S i

theorem drift_bounds (hm : MonotoneObjective f) (hf : Submodular f)
    (h : Valid M f V z O d) (ha : d.A ⊆ U) (hs : U ⊆ S) :
    let D := ownerSet f V z O ∅ ∪ exterior f V z M O
    gains M f d U S ≤ increase M f V z O d U S (j M) ∧
    increase M f V z O d U S (q M) + increase M f V z O d U S (j M) ≤
      Master.Probe.lostSample M f V z O d.A U S - Master.Probe.damage M f V z D d.A U S := by
  have hx (i : Fin n) (hi : i ∈ roster M f d.A U) :=
    chosen M f d.A U ha h.indep (show ring (roster M f d.A U) i = some i by simp [ring,hi])
  have he (i : Fin n) (hi : i ∈ roster M f d.A U) :=
    erasure M f V z O d S i hm hf h (mem_sdiff.mp (hx i hi).1).2
      (hx i hi).2 (hs (mem_sdiff.mp (hx i hi).1).1)
  constructor
  · exact sum_le_sum fun i hi => sub_nonneg.mp (he i hi).1
  · simp only [increase,Master.Probe.lostSample,Master.Probe.damage,
      ← sum_add_distrib,← sum_sub_distrib]
    apply sum_le_sum
    intro i hi
    have ht := (he i hi).2
    linarith only [ht]

theorem marked (hm : MonotoneObjective f) (hf : Submodular f)
    (s : ℝ) (l : List ℝ) (ho : l.Pairwise (· ≤ ·)) (hl : ∀ v ∈ l, v ≤ s)
    (b : Fin n → ℝ) (w : Marks n l) :
    let L := run M f (visible b) l ∅ w
    let e := record M f V z O L
    Valid M f V z O e ∧ e.A ⊆ visible b s ∧
      e.B = highBuys (exterior f V z M O) f V z L := by
  obtain ⟨ha,hi⟩ := Master.state M f l s b w ho hl
  exact ⟨valid_record M f V z O _ hm hf hi,by rwa [selected],buyers_eq M f V z O _⟩

end
end Secretary.Payments.Track
